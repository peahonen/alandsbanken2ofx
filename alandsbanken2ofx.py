#!/usr/bin/env python3
"""Offline Ålandsbanken statement converter (Finnish layout).

Python 3.9+; Poppler pdftotext is required only for PDF inputs.
Examples:
  python3 alandsbanken2ofx.py --test ./statements
  python3 alandsbanken2ofx.py --output-dir ./import ./statements
  python3 alandsbanken2ofx.py --format csv sample.txt
The test mode never writes import files. It reports all file-level failures
and checks duplicates, overlaps and continuity across the valid statements.
Supports Finnish statements with earlier balance dates and recognised
Prime-rate notices. Unknown layouts fail closed. No third-party Python packages or network access are used.
"""
import argparse
import csv
import hashlib
import re
import subprocess
import sys
from dataclasses import dataclass, field
from datetime import date, datetime, timedelta
from decimal import Decimal
from pathlib import Path
from xml.sax.saxutils import escape

MONEY = r"(?:\d{1,3}(?:[. ]\d{3})+|\d+),\d{2}[+-]"
D = r"\d{2}\.\d{2}\.(?:\d{4}|\d{2})"
BOOK = re.compile(rf"^\s*KIRJAUSPÄIVÄ\s+({D})(?:\s+SALDO\s+({D})\s+({MONEY}))?\s*$")
BALANCE = re.compile(rf"^\s*SALDO\s+({D})\s+({MONEY})\s*$")
SUMMARY = re.compile(rf"^\s*YHTEENVETOTIEDOT\s+SALDO\s+({D})\s+({MONEY})\s*$")
TX = re.compile(rf"^\s*(\d{{18}})\s+(?:([A-Z])\s+)?(\d{{4}})\s+(.+?)\s{{2,}}(\d+)\s+({MONEY})\s*$")
VALUE = re.compile(r"^\s*(?:(\d{4,6}-\d+)\s+)?(\d{4})\s+(.+?)\s*$")
TOTAL = re.compile(rf"^\s*(PANOT/KK|OTOT/KK|PANOT/VUOSI|OTOT/VUOSI|KÄYTTÖVARA)\s+({MONEY})\s*$")
PAGE = re.compile(r"\bSIVU\s+(\d+)\s*\(\s*(\d+)\s*\)")
PERIOD = re.compile(rf"\bKAUSI\s+({D})\s*[-–]\s*({D})")
IBAN = re.compile(r"\bIBAN[ \t]+(FI\d{2}(?:[ \t]*\d){14})(?!\d)")
BIC = re.compile(r"\bBIC[ \t]+([A-Z]{6}[A-Z0-9]{2}(?:[A-Z0-9]{3})?)\b")
FOOTER = re.compile(r"^\s*(?:\d+-\d+\s+)?Postiosoite\s+Käyntiosoite")
HEADERS = ("ARKISTOINTITUNNUS", "MAKSUP", "SAAJA/MAKSAJA", "MÄÄRÄ")
# Recognise this bank's informational notice only after the financial summary.
# Do not silently skip arbitrary text/amounts in the summary.
PRIME_NOTICE = tuple(re.compile(pattern, re.IGNORECASE) for pattern in (
    r"ÅLANDSBANKEN ABP ON PÄÄTTÄNYT",
    r"(?:KOROTTAA|LASKEA|ALENTAA) PRIME-KORON",
    r"\d+,\d+ PROSENTISTA \d+,\d+ PROSENTTIIN\.",
    r"MUUTOS TULEE VOIMAAN \d{1,2}\. [A-ZÅÄÖ]+(?: \d{4})?\.?",
))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def money(s):
    v = Decimal(s[:-1].replace(".", "").replace(" ", "").replace(",", "."))
    return -v if s.endswith("-") else v


def fmt(v):
    return f"{v:.2f}"


def full_date(s, anchor=None):
    if len(s.split(".")[-1]) == 4:
        return datetime.strptime(s, "%d.%m.%Y").date()
    d, m, yy = map(int, s.split("."))
    if anchor is None:
        return date(2000 + yy, m, d)
    years = [y for y in range(anchor.year - 100, anchor.year + 101) if y % 100 == yy]
    return date(min(years, key=lambda y: abs(y - anchor.year)), m, d)


def short_date(s, anchor):
    day, month = int(s[:2]), int(s[2:])
    candidates = []
    for year in (anchor.year - 1, anchor.year, anchor.year + 1):
        try:
            candidates.append(date(year, month, day))
        except ValueError:
            pass
    require(candidates, f"invalid DDMM date: {s}")
    return min(candidates, key=lambda d: abs(d - anchor))


@dataclass
class Transaction:
    archive: str
    number: int
    booking: date
    payment: date
    payee: str
    amount: Decimal
    code: str = ""
    value: date = None
    kind: str = ""
    counteraccount: str = ""
    details: list = field(default_factory=list)

    @property
    def memo(self):
        parts = [self.kind, self.counteraccount]
        parts += self.details
        return " | ".join(x for x in parts if x)


@dataclass
class Statement:
    path: Path
    account: str
    bic: str
    start: date
    end: date
    opening: Decimal
    closing: Decimal
    closing_date: date
    transactions: list

    def signature(self):
        return (self.account, self.bic, self.start, self.end,
                self.opening, self.closing, self.closing_date, self.transactions)


def read_input(path):
    if path.suffix.lower() == ".txt":
        return path.read_text(encoding="utf-8-sig")
    try:
        p = subprocess.run(["pdftotext", "-layout", "-enc", "UTF-8", str(path.resolve()), "-"],
                           capture_output=True, check=True)
    except FileNotFoundError:
        raise ValueError("pdftotext is not installed; install Poppler")
    except subprocess.CalledProcessError:
        raise ValueError("pdftotext failed (encrypted, damaged, or unreadable PDF)")
    return p.stdout.decode("utf-8-sig")


def parse(path):
    pages = [p for p in read_input(path).split("\f") if p.strip()]
    require(pages, "empty document")
    account = bic = start = end = None
    booking = opening = closing = closing_date = current = None
    txs, totals = [], {}
    running = None
    summary = False
    notice_index = 0

    def finish():
        nonlocal current
        if current is not None:
            require(current.value is not None, f"transaction {current.number}: missing value date/type line")
            txs.append(current)
            current = None

    for page_no, page in enumerate(pages, 1):
        lines = page.splitlines()
        header_index = next((i for i, l in enumerate(lines) if all(h in l for h in HEADERS)), None)
        require(header_index is not None, f"page {page_no}: missing transaction header")
        header = "\n".join(lines[:header_index])
        page_match = PAGE.search(header)
        require(page_match and tuple(map(int, page_match.groups())) == (page_no, len(pages)),
                f"page {page_no}: missing/out-of-order page or page count mismatch")
        pm, im, bm = PERIOD.search(header), IBAN.search(header), BIC.search(header)
        if page_no == 1:
            require(pm and im and bm, "missing statement period, account IBAN or BIC")
            start, end = map(full_date, pm.groups())
            require(start <= end, "invalid statement period")
            account = re.sub(r"\s", "", im[1])
            bic = bm[1]
            require(re.search(r"\bEUR\b", header), "only EUR statements supported")
        else:
            if pm:
                require(tuple(map(full_date, pm.groups())) == (start, end), "page period changed")
            if im:
                require(re.sub(r"\s", "", im[1]) == account, "page account changed")
            if bm:
                require(bm[1] == bic, "page BIC changed")
        require(header_index+1 < len(lines) and "ARVOPV" in lines[header_index+1]
                and "VIESTI" in lines[header_index+1], "missing second header line")
        footer_seen = False
        for line_no, line in enumerate(lines[header_index+2:], header_index+3):
            s = line.strip()
            if FOOTER.match(line):
                footer_seen = True
                break
            if not s:
                continue
            where = f"page {page_no}, line {line_no}"
            if m := SUMMARY.fullmatch(line):
                finish()
                require(not summary, f"{where}: duplicate statement summary")
                closing = money(m[2])
                closing_date = full_date(m[1], end)
                # The calendar period may end on a weekend or bank holiday.
                # No booking may occur after the actual reported closing date.
                require(start <= closing_date <= end,
                        f"{where}: closing balance date outside statement period")
                require(not txs or txs[-1].booking <= closing_date,
                        f"{where}: closing balance date precedes last booking")
                summary = True
                continue
            if summary:
                m = TOTAL.fullmatch(line)
                if m:
                    require(notice_index == 0, f"{where}: unexpected financial field after bank notice")
                    require(m[1] not in totals, f"{where}: duplicate summary field")
                    totals[m[1]] = money(m[2])
                    continue
                require({"PANOT/KK", "OTOT/KK"} <= totals.keys()
                        and notice_index < len(PRIME_NOTICE)
                        and len(line) - len(line.lstrip()) >= 30
                        and PRIME_NOTICE[notice_index].fullmatch(s),
                        f"{where}: unrecognised summary line")
                notice_index += 1
                continue
            if m := BOOK.fullmatch(line):
                finish()
                booking = full_date(m[1], start)
                require(start <= booking <= end, f"{where}: booking date outside period")
                if txs:
                    require(booking >= txs[-1].booking, f"{where}: booking dates out of order")
                if m[3]:
                    b = money(m[3])
                    require(full_date(m[2], start) <= booking, f"{where}: balance date after booking")
                    if opening is None:
                        require(not txs, f"{where}: first balance follows transactions")
                        opening = running = b
                    else:
                        require(b == running, f"{where}: intermediate balance mismatch")
                continue
            if m := BALANCE.fullmatch(line):
                finish()
                b = money(m[2])
                if opening is None:
                    require(not txs, f"{where}: opening balance follows transactions")
                    opening = running = b
                else:
                    require(b == running, f"{where}: intermediate balance mismatch")
                continue
            if m := TX.fullmatch(line):
                finish()
                require(booking is not None and opening is not None, f"{where}: transaction before booking/opening balance")
                archive, code, paydate, payee, number, amount = m.groups()
                number = int(number)
                # Statement transaction numbers in the sample are sequential.
                require(number == len(txs)+1, f"{where}: expected transaction {len(txs)+1}, got {number}")
                current = Transaction(archive, number, booking, short_date(paydate, booking),
                                      payee.strip(), money(amount), code or "")
                running += current.amount
                continue
            require(current is not None, f"{where}: unrecognised transaction-area line")
            if current.value is None:
                m = VALUE.fullmatch(line)
                require(m, f"{where}: malformed value date/type line")
                current.counteraccount = m[1] or ""
                current.value = short_date(m[2], current.booking)
                current.kind = m[3]
            else:
                # The sample indents free-form details to column 36.
                # A misplaced amount-like/new transaction line must not silently become memo.
                indent = len(line) - len(line.lstrip())
                require(indent >= 30 and not re.search(rf"\s{{2,}}{MONEY}\s*$", line),
                        f"{where}: unrecognised continuation")
                current.details.append(s)
        require(footer_seen, f"page {page_no}: missing expected footer")
    finish()
    require(opening is not None and closing is not None and summary, "missing opening or closing balance")
    require(notice_index in (0, len(PRIME_NOTICE)), "incomplete bank Prime-rate notice")
    require("PANOT/KK" in totals and "OTOT/KK" in totals, "missing monthly credit/debit totals")
    require(len({t.archive for t in txs}) == len(txs), "duplicate archive identifier within statement")
    credits = sum((t.amount for t in txs if t.amount > 0), Decimal(0))
    debits = sum((t.amount for t in txs if t.amount < 0), Decimal(0))
    require(credits == totals["PANOT/KK"], f"credit total mismatch: calculated {credits}, statement {totals['PANOT/KK']}")
    require(debits == totals["OTOT/KK"], f"debit total mismatch: calculated {debits}, statement {totals['OTOT/KK']}")
    require(opening + credits + debits == closing,
            f"balance mismatch: calculated {opening+credits+debits}, statement {closing}")
    return Statement(path, account, bic, start, end, opening, closing, closing_date, txs)


def validate_batch(statements):
    groups, errors, warnings = {}, [], []
    for s in statements:
        groups.setdefault(s.account, []).append(s)
    for account, group in groups.items():
        group.sort(key=lambda s: (s.start, s.end, str(s.path)))
        unique, seen = [], {}
        for s in group:
            if unique and s.signature() == unique[-1].signature():
                warnings.append(f"duplicate identical statement skipped: {s.path}")
                continue
            if unique:
                prev = unique[-1]
                if prev.bic != s.bic:
                    errors.append(f"conflicting BIC for account ending {account[-4:]}")
                if s.start <= prev.end:
                    errors.append(f"overlapping statements: {prev.path} / {s.path}")
                elif s.start != prev.end + timedelta(days=1):
                    warnings.append(f"period gap: {prev.end} -> {s.start}, account ending {account[-4:]}; continuity unverified")
                elif prev.closing != s.opening:
                    errors.append(f"balance discontinuity: {prev.path} / {s.path} ({prev.closing} != {s.opening})")
            for t in s.transactions:
                if t.archive in seen:
                    errors.append(f"duplicate transaction archive ID across {seen[t.archive]} / {s.path}")
                seen[t.archive] = s.path
            unique.append(s)
        groups[account] = unique
    return groups, errors, warnings


def fitid(account, t):
    # Direct bank archive ID, namespaced by account; stable across exports.
    return hashlib.sha256(f"{account}:{t.archive}".encode()).hexdigest()


def write_csv(path, group):
    with path.open("x", encoding="utf-8", newline="") as f:
        w = csv.writer(f)
        w.writerow(["Date", "Description", "Amount", "Memo", "Archive ID",
                    "Payment date", "Value date", "Transaction type", "Transaction number"])
        for s in group:
            for t in s.transactions:
                w.writerow([t.booking.isoformat(), t.payee, fmt(t.amount), t.memo,
                            t.archive, t.payment.isoformat(), t.value.isoformat(), t.kind, t.number])


def write_ofx(path, group):
    # OFX 1.02 SGML; UTF-8 keeps Finnish and Swedish characters.
    first, last = group[0], group[-1]
    account = first.account
    def tag(name, value):
        return f"<{name}>{escape(str(value))}\n"
    def dt(d):
        return d.strftime("%Y%m%d") + "120000"
    out = ["OFXHEADER:100\nDATA:OFXSGML\nVERSION:102\nSECURITY:NONE\nENCODING:UTF-8\nCHARSET:NONE\nCOMPRESSION:NONE\nOLDFILEUID:NONE\nNEWFILEUID:NONE\n\n",
           "<OFX>\n<SIGNONMSGSRSV1>\n<SONRS>\n<STATUS>\n<CODE>0\n<SEVERITY>INFO\n</STATUS>\n",
           tag("DTSERVER", dt(last.end)), "<LANGUAGE>ENG\n</SONRS>\n</SIGNONMSGSRSV1>\n",
           "<BANKMSGSRSV1>\n<STMTTRNRS>\n<TRNUID>1\n<STATUS>\n<CODE>0\n<SEVERITY>INFO\n</STATUS>\n",
           "<STMTRS>\n<CURDEF>EUR\n<BANKACCTFROM>\n",
           tag("BANKID", first.bic), tag("ACCTID", account), "<ACCTTYPE>CHECKING\n</BANKACCTFROM>\n<BANKTRANLIST>\n",
           tag("DTSTART", dt(first.start)), tag("DTEND", dt(last.end))]
    for s in group:
        for t in s.transactions:
            out.extend(["<STMTTRN>\n", tag("TRNTYPE", "CREDIT" if t.amount >= 0 else "DEBIT"),
                        tag("DTPOSTED", dt(t.booking)), tag("DTUSER", dt(t.payment)),
                        tag("TRNAMT", fmt(t.amount)), tag("FITID", fitid(account, t)),
                        tag("NAME", t.payee[:32]),
                        tag("MEMO", (" | ".join(x for x in [t.payee, t.memo] if x))[:255]),
                        "</STMTTRN>\n"])
    out.extend(["</BANKTRANLIST>\n<LEDGERBAL>\n", tag("BALAMT", fmt(last.closing)),
                tag("DTASOF", dt(last.closing_date)), "</LEDGERBAL>\n</STMTRS>\n</STMTTRNRS>\n</BANKMSGSRSV1>\n</OFX>\n"])
    with path.open("x", encoding="utf-8", newline="\n") as f:
        f.write("".join(out))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("inputs", nargs="+", type=Path, help="PDF/TXT files or directories (recursive)")
    ap.add_argument("--test", "--dry-run", action="store_true", help="validate only; write nothing")
    ap.add_argument("--format", choices=["csv", "ofx", "both"], default="both")
    ap.add_argument("--output-dir", type=Path, default=Path("import"))
    ap.add_argument("--strict-gaps", action="store_true", help="treat missing statement periods as errors")
    args = ap.parse_args()
    paths = set()
    for p in args.inputs:
        if p.is_dir():
            paths.update(f.resolve() for f in p.rglob("*") if f.is_file() and f.suffix.lower() in (".pdf", ".txt"))
        elif p.is_file() and p.suffix.lower() in (".pdf", ".txt"):
            paths.add(p.resolve())
        else:
            ap.error(f"not a PDF/TXT file or directory: {p}")
    if not paths:
        ap.error("no input files found")
    statements, errors = [], []
    for p in sorted(paths):
        try:
            s = parse(p)
            statements.append(s)
            balance_note = f"; closing balance as of {s.closing_date}" if s.closing_date != s.end else ""
            print(f"PASS {p.name}: {s.start} – {s.end}; {len(s.transactions)} transactions; account …{s.account[-4:]}; balances and monthly totals OK{balance_note}")
        except (ValueError, OSError, UnicodeError) as e:
            errors.append(f"{p}: {e}")
    groups, batch_errors, warnings = validate_batch(statements)
    errors.extend(batch_errors)
    for message in warnings:
        if args.strict_gaps and message.startswith("period gap:"):
            errors.append(message)
        else:
            print(f"WARN {message}")
    for message in errors:
        print(f"FAIL {message}", file=sys.stderr)
    print(f"Checked {len(paths)} files: {len(statements)} parsed, {len(errors)} error(s), "
          f"{sum(len(g) for g in groups.values())} unique statements, {len(groups)} accounts, "
          f"{sum(len(s.transactions) for g in groups.values() for s in g)} transactions")
    if errors:
        print("FAILED: no import files written.", file=sys.stderr)
        return 1
    if args.test:
        print("PASS: consistency checks completed; no import files written.")
        return 0
    outputs = []
    for account, group in sorted(groups.items()):
        stem = f"alandsbanken_{account[-4:]}_{hashlib.sha256(account.encode()).hexdigest()[:10]}_{group[0].start}_{group[-1].end}"
        for ext, writer in (("csv", write_csv), ("ofx", write_ofx)):
            if args.format in (ext, "both"):
                outputs.append((args.output_dir / f"{stem}.{ext}", writer, group))
    try:
        require(not any(p.exists() for p, _, _ in outputs), "output already exists; choose a fresh output directory")
        args.output_dir.mkdir(parents=True, exist_ok=True)
        for p, writer, group in outputs:
            writer(p, group)
            print(f"Wrote {p}")
    except (ValueError, OSError) as e:
        print(f"Export error: {e}; inspect the output directory for partial output.", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
