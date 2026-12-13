#!/usr/bin/env python3
"""Tie the limits kernel to lines of the Code of Administrative Offences.

Three things are read.

1. Articles 30 to 32-1 write the limits of each kind of penalty and to whom a
   kind is not applied. Every sanction of the Special Part (a line that starts
   with «тягне» or «тягнуть») is read for the kinds it sets and their terms.
2. Article 38 writes the time within which a penalty may be imposed: a general
   rule for cases a court does not hear, a general rule for cases it does, and
   special rules for listed articles. Each general rule names the parts it
   yields to.
3. Article 221 lists the articles a court hears, article 222-1 the articles
   the border service hears.

A term is kept in the unit the text writes; units are not converted. A sanction
line that mentions a kind in a wording the parser does not know stops the build.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CORPUS = ROOT.parent / "source-of-truth"
DEFAULT_SKELETON = ROOT.parent / "skeleton"

CORPUS_COMMIT = "736055ecb1cecf8a1a739a04ae59545ebcbd44fd"
SKELETON_COMMIT = "19efb0127dc0829e390e164e9a661e62ed630a57"
SOURCE_SHA256 = "3293361485b42657a2fd5fc686e196c3d4987e95e2076b4b0251d962e25759b0"
NREG = "8073-10"
EDITION_DATE = "2026-11-15"
EXPECTED_ARTICLES = 784

HEADING_RE = re.compile(r"^###### Стаття\s+(\d+(?:\s*-\s*\d+)*)\.?\s*(.*)$")
SECTION_RE = re.compile(r"^#{1,5}\s+\S")
LINK_RE = re.compile(r"\[([^\]]*)\]\([^)]*\)")

WORDS = {
    "одного": 1, "один": 1, "одна": 1, "двох": 2, "два": 2, "трьох": 3, "три": 3, "п'яти": 5,
    "шести": 6, "семи": 7, "десяти": 10, "десять": 10, "дванадцяти": 12, "вісімнадцяти": 18, "п'ятнадцяти": 15, "п'ятнадцять": 15,
    "двадцяти": 20, "тридцяти": 30, "сорока": 40, "п'ятдесяти": 50, "шістдесяти": 60,
    "ста": 100, "двохсот": 200, "трьохсот": 300,
}
WORD = "(?:" + "|".join(sorted(WORDS, key=len, reverse=True)) + ")"
N = "(" + WORD + "(?: " + WORD + ")?)"
UNITS = {
    "діб": "day", "годин": "hour", "місяця": "month", "місяців": "month",
    "року": "year", "років": "year", "рік": "year", "роки": "year",
}
U = "(" + "|".join(sorted(UNITS, key=len, reverse=True)) + ")"
TERM = (
    "(?:на строк|строком) (?:від " + N + "(?: (місяців))? до " + N + " " + U
    + "|до " + N + " " + U + "|(?:на )?" + N + " " + U + ")"
)
KINDS = {
    "community": r"громадськ\S+ робот\S+ " + TERM,
    "useful": r"суспільно корисних робіт " + TERM,
    "correctional": r"виправн\S+ робот\S+ " + TERM + r" з відрахуванням (?:до )?двадцяти (?:процентів|відсотків) заробітку",
    "guardhouse": r"арешт\S* з утриманням на гауптвахті " + TERM,
    "arrest": r"адміністративн\S+ арешт\S* " + TERM,
    "driving": r"позбавлення\S* права керування транспортн\S+ засоб\S+ " + TERM,
    "otherRight": r"позбавлення\S* права керування (?:всіма видами плавучих засобів|зазначеними машинами) " + TERM,
    "hunting": r"позбавлення\S* права полювання " + TERM,
    "positions": r"позбавлення\S* права обіймати певні посади або займатися певною діяльністю " + TERM,
}
KIND_RE = {kind: re.compile(pattern) for kind, pattern in KINDS.items()}
# Every mention of a kind must be read: (mention, the kinds that account for it).
MENTIONS = [
    (re.compile(r"громадськ\S+ робот"), ("community",)),
    (re.compile(r"суспільно корисн"), ("useful",)),
    (re.compile(r"виправн\S+ робот"), ("correctional",)),
    (re.compile(r"арешт"), ("arrest", "guardhouse")),
    (re.compile(r"права керування"), ("driving", "otherRight")),
    (re.compile(r"права полювання"), ("hunting",)),
    (re.compile(r"права обіймати"), ("positions",)),
]
SANCTION_RE = re.compile(r"^(?:тягне|тягнуть) ")

ORDINALS = {
    "перш": 1, "друг": 2, "трет": 3, "четверт": 4, "п'ят": 5, "шост": 6, "сьом": 7, "восьм": 8,
    "дев'ят": 9, "десят": 10, "одинадцят": 11, "дванадцят": 12, "тринадцят": 13,
}
TOKEN_RE = re.compile(r"(?<![\d-])(\d+(?:-\d+)*)(?:\s+-\s+(\d+(?:-\d+)*))?(?![\d-])")

# line -> (name, wording on the softened line)
LIMIT_RULES = {
    1140: ("hunting", "права полювання застосовується на строк до " + N + " років за грубе або систематичне порушення"),
    1143: ("driving", "права керування транспортними засобами застосовується на строк до " + N
           + " років за грубе або повторне порушення порядку користування цим правом або на строк до " + N
           + " років за систематичне порушення"),
    1155: ("positionsUnlisted", "призначається судом на строк від " + N + " місяців до " + N
           + " року незалежно від того чи передбачене воно в санкції"),
    1158: ("positions", "призначаються судом строком на " + N + " рік коли їх спеціально передбачено в санкції"),
    1170: ("community", "громадські роботи призначаються .* на строк від " + N + " до " + N + " годин"),
    1173: ("communityBarred", r"^громадські роботи не призначаються особам з інвалідністю першої або другої групи "
           r"вагітним жінкам жінкам старше (\d+) років та чоловікам старше (\d+) років$"),
    1182: ("correctional", "виправні роботи застосовуються на строк до " + N + " місяців .* з відрахуванням до "
           + N + " процентів її заробітку"),
    1194: ("useful", "суспільно корисні роботи призначаються .* на строк від " + N + " до " + N + " годин"),
    1197: ("usefulBarred", r"^суспільно корисні роботи не призначаються особам з інвалідністю першої або другої групи "
           r"вагітним жінкам жінкам старше (\d+) років та чоловікам старше (\d+) років$"),
    1206: ("arrest", "адміністративний арешт установлюється .* на строк до " + N + " діб"),
    1209: ("arrestBarred", "^адміністративний арешт не може застосовуватись до вагітних жінок жінок що мають дітей "
           "віком до " + N + " років до осіб які не досягли " + N + " років до осіб з інвалідністю першої і другої груп$"),
    1218: ("guardhouse", "арешт з утриманням на гауптвахті встановлюється .* на строк до " + N + " діб"),
    1221: ("guardhouseBarred", "^арешт з утриманням на гауптвахті не може застосовуватися до військовослужбовців жінок$"),
}
# Lines of articles 30 to 32-1 that speak of a term or of a bar and are not read, with the reason.
LIMIT_SKIPPED = {
    1149: "driving ban and persons with disabilities: no number",
    1152: "hunting ban and persons who live by hunting: no number",
}
LIMIT_ARTICLES = {(30,), (30, 1), (31,), (31, 1), (32,), (32, 1)}
LIMIT_MARK = re.compile(r"на строк|строком|не призначаються|не може застосовуват")

PART_ONE = ("не пізніш як через два місяці з дня вчинення правопорушення .* крім справ про адміністративні "
            r"правопорушення зазначених у частинах (\S+) і (\S+) цієї статті та за винятком випадків коли справи "
            "про адміністративні правопорушення відповідно до цього кодексу підвідомчі суду")
PART_TWO = ("^якщо справи про адміністративні правопорушення відповідно до цього кодексу чи інших законів підвідомчі "
            "суду .* не пізніш як через три місяці з дня вчинення правопорушення .* крім справ про адміністративні "
            r"правопорушення зазначені у частинах (\S+) (\S+) цієї статті$")
SPECIAL_START = "адміністративне стягнення за вчинення "
TIME_SKIPPED = {11: "у разі закриття кримінального провадження"}
COURT_LINE = 11343
BORDER_LINE = 11385


def number_of(phrase: str) -> int:
    return sum(WORDS[word] for word in phrase.split(" "))


def ordinal_of(word: str) -> int:
    for stem in sorted(ORDINALS, key=len, reverse=True):
        if word.startswith(stem) and len(word) - len(stem) <= 3:
            return ORDINALS[stem]
    raise ParseError(f"ordinal: {word}")


def term_of(groups: tuple) -> dict:
    low, low_unit, high, unit, upto, upto_unit, fixed, fixed_unit = groups
    if high:
        unit = UNITS[unit]
        return {"low": number_of(low), "lowUnit": "month" if low_unit else unit, "high": number_of(high), "unit": unit}
    if upto:
        return {"low": None, "lowUnit": UNITS[upto_unit], "high": number_of(upto), "unit": UNITS[upto_unit]}
    value = number_of(fixed)
    return {"low": value, "lowUnit": UNITS[fixed_unit], "high": value, "unit": UNITS[fixed_unit]}


def penalties_in(soft: str, line_no: int) -> list[dict]:
    found: list[dict] = []
    counts: dict[str, int] = defaultdict(int)
    for kind, pattern in KIND_RE.items():
        for match in pattern.finditer(soft):
            counts[kind] += 1
            found.append({"kind": kind, "at": match.start(), **term_of(match.groups())})
    for mention, kinds in MENTIONS:
        if len(mention.findall(soft)) != sum(counts[kind] for kind in kinds):
            raise ParseError(f"line {line_no}: unread {kinds[0]}: {soft}")
    found.sort(key=lambda item: item["at"])
    for item in found:
        del item["at"]
    return found


def plain(line: str) -> str:
    text = LINK_RE.sub(r"\1", line).replace("’", "'").replace("ʼ", "'").replace("\\", "")
    return re.sub(r"\s+", " ", text).lower()


def parts_before(before: str) -> list[int]:
    start = before.rfind("частин")
    if start < 0:
        return []
    phrase = before[start:]
    found = re.fullmatch(r"частин\S+ ([^\d()]+?) статті ", phrase)
    if not found:
        return []
    parts: list[int] = []
    for piece in re.split(r", | і | та ", found.group(1)):
        ends = [ordinal_of(word) for word in re.split(r"\s+-\s+", piece.strip())]
        if len(ends) == 1:
            parts.append(ends[0])
        elif len(ends) == 2 and ends[0] < ends[1]:
            parts.extend(range(ends[0], ends[1] + 1))
        else:
            raise ParseError(f"parts: {phrase}")
    if parts != sorted(set(parts)):
        raise ParseError(f"parts: {phrase}")
    return parts


def entries_in(text: str, known: set[tuple[int, ...]], line_no: int) -> list[dict]:
    """Article numbers and ranges of article numbers a line lists, with the parts it names."""
    entries: list[dict] = []
    for match in TOKEN_RE.finditer(text):
        first = tuple(int(piece) for piece in match.group(1).split("-"))
        if match.group(2):
            lo, hi = first, tuple(int(piece) for piece in match.group(2).split("-"))
        else:
            # «41-1» is an article, «101-103» and «164-5-164-8» are ranges: the headings decide.
            splits = [(first[:cut], first[cut:]) for cut in range(1, len(first))]
            ranges = [(a, b) for a, b in splits if a in known and b in known and a < b]
            if (first in known) + len(ranges) != 1:
                raise ParseError(f"line {line_no}: article token {match.group(0)}")
            lo, hi = (first, first) if first in known else ranges[0]
        if lo not in known or hi not in known or lo > hi:
            raise ParseError(f"line {line_no}: unknown article in {match.group(0)}")
        parts = parts_before(text[: match.start()])
        if parts and lo != hi:
            raise ParseError(f"line {line_no}: parts of a range {match.group(0)}")
        entries.append({"lo": code_of(lo), "hi": code_of(hi), "parts": parts, "text": match.group(0)})
    return entries


def walk(lines: list[str]) -> dict:
    sanctions: list[dict] = []
    limits: list[dict] = []
    time_parts: list[dict] = []
    raw: dict[int, tuple[dict, str]] = {}
    article: dict | None = None
    seen: dict[tuple[int, ...], int] = defaultdict(int)
    headings = 0
    struck = False
    paragraph = 0
    previous = ""
    for line_no, line in enumerate(lines, 1):
        opening = "/\\*" in line
        closing = "\\*/" in line
        if line.lstrip().startswith(">"):
            if closing:
                struck = False
            continue
        heading = HEADING_RE.match(line)
        if heading:
            key = parse_key(heading.group(1))
            headings += 1
            seen[key] += 1
            article = {
                "article": "-".join(str(part) for part in key),
                "code": code_of(key),
                "headingOrdinal": seen[key],
                "excluded": "виключено" in heading.group(2).lower(),
            }
            struck = (struck or opening) and not closing
            paragraph = 0
            previous = ""
            continue
        if SECTION_RE.match(line):
            article = None
            struck = (struck or opening) and not closing
            continue
        inside = struck or opening
        struck = inside and not closing
        if inside or article is None or not line.strip() or line.startswith("<a "):
            continue
        soft = soften(line)
        if not soft:
            continue
        paragraph += 1
        where = {k: article[k] for k in ("article", "code", "headingOrdinal", "excluded")} | {"line": line_no}
        if SANCTION_RE.match(soft):
            sanctions.append(
                where
                | {
                    "fine": "штраф" in soft,
                    "warning": "попередження" in soft,
                    "penalties": penalties_in(soft, line_no),
                    "repeatWord": "повторн" in previous,
                    "twiceWord": "двічі" in previous,
                }
            )
        elif key in LIMIT_ARTICLES and LIMIT_MARK.search(soft):
            if line_no in LIMIT_RULES:
                name, wording = LIMIT_RULES[line_no]
                found = re.search(wording, soft)
                if not found:
                    raise ParseError(f"line {line_no}: limit {name} is worded differently: {soft}")
                values = [int(g) if g.isdigit() else number_of(g) for g in found.groups()]
                limits.append(where | {"name": name, "values": values})
            elif line_no not in LIMIT_SKIPPED:
                raise ParseError(f"line {line_no}: unread limit: {soft}")
        if key == (38,):
            time_parts.append(where | {"part": paragraph, "soft": soft, "plain": plain(line)})
        if line_no in (COURT_LINE, BORDER_LINE):
            raw[line_no] = (where, plain(line))
        previous = soft
    known = set(seen)
    return {
        "headings": headings,
        "sanctions": sanctions,
        "limits": limits,
        "time": time_rules(time_parts, known),
        "court": listing(raw, COURT_LINE, (221,), known),
        "border": listing(raw, BORDER_LINE, (222, 1), known),
    }


def listing(raw: dict, line_no: int, key: tuple[int, ...], known: set) -> dict:
    if line_no not in raw or raw[line_no][0]["code"] != code_of(key):
        raise ParseError(f"line {line_no} is not in article {key}")
    where, text = raw[line_no]
    return where | {"entries": entries_in(text, known, line_no)}


def time_rules(parts: list[dict], known: set) -> dict:
    by_part = {item["part"]: item for item in parts}
    one = re.search(PART_ONE, by_part[1]["soft"])
    two = re.search(PART_TWO, by_part[2]["soft"])
    if not one or not two:
        raise ParseError("article 38: a general rule is worded differently")
    lo, hi = ordinal_of(two.group(1)), ordinal_of(two.group(2))
    if not lo < hi:
        raise ParseError("article 38 part 2: range")
    special: list[dict] = []
    for part in sorted(by_part):
        item = by_part[part]
        if part <= 2:
            continue
        if not item["soft"].startswith(SPECIAL_START):
            if not item["soft"].startswith(TIME_SKIPPED.get(part, "\0")):
                raise ParseError(f"line {item['line']}: unread part of article 38")
            continue
        for entry in entries_in(item["plain"], known, item["line"]):
            if entry["lo"] != entry["hi"]:
                raise ParseError(f"line {item['line']}: a range in article 38")
            special.append({"part": part, "line": item["line"], "code": entry["lo"], "parts": entry["parts"], "text": entry["text"]})
    head = lambda item: {k: item[k] for k in ("article", "code", "headingOrdinal", "excluded", "line")}
    return {
        "partOne": head(by_part[1]) | {"yieldsTo": [ordinal_of(one.group(1)), ordinal_of(one.group(2))]},
        "partTwo": head(by_part[2]) | {"yieldsTo": list(range(lo, hi + 1))},
        "special": special,
        "classNamedInPart": [p for p in sorted(by_part) if "пов'язаного з корупцією" in by_part[p]["soft"]],
    }


class ParseError(ValueError):
    pass


def parse_key(raw: str) -> tuple[int, ...]:
    parts = tuple(int(piece) for piece in re.split(r"\s*-\s*", raw) if piece)
    if not parts or len(parts) > 3 or any(part <= 0 for part in parts):
        raise ParseError(f"article key: {raw}")
    return parts


def code_of(key: tuple[int, ...]) -> int:
    a = key[0]
    b = key[1] if len(key) > 1 else 0
    c = key[2] if len(key) > 2 else 0
    if b >= 100 or c >= 100:
        raise ParseError(f"article key does not fit the code: {key}")
    return a * 10000 + b * 100 + c


def soften(line: str) -> str:
    text = (
        line.replace("’", "'")
        .replace("‘", "'")
        .replace("ʼ", "'")
        .replace("`", "'")
    )
    text = LINK_RE.sub(r"\1", text)
    text = re.sub(r"<[^>]+>", " ", text)
    text = text.replace("\\", "")
    text = text.lower()
    text = re.sub(r"[^0-9a-zа-яіїєґ'\s]", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def git_head(path: Path) -> str:
    result = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "HEAD"], check=True, capture_output=True, text=True
    )
    return result.stdout.strip()


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_against_skeleton(records: list[dict], skeleton: Path) -> None:
    saved = json.loads((skeleton / "data" / "skeleton.json").read_text(encoding="utf-8"))
    act = next(item for item in saved["acts"] if item["slug"] == NREG)
    if act["lean"] != "administrativeOffenses" or len(act["articles"]) != EXPECTED_ARTICLES:
        raise ParseError("skeleton code of administrative offences changed")
    groups: dict[int, list[dict]] = defaultdict(list)
    for article in act["articles"]:
        groups[article["code"]].append(article)
    for record in records:
        group = groups.get(record["code"])
        if not group or len(group) != 1 or record["headingOrdinal"] != 1:
            raise ParseError(f"line {record['line']}: code {record['code']} is not one article")
        if group[0]["excluded"] or record["excluded"]:
            raise ParseError(f"line {record['line']}: excluded article")


def check_sanctions_against_skeleton(records: list[dict], skeleton: Path) -> None:
    """Article 163 has two official headings, the first one excluded: the heading ordinal picks the article."""
    saved = json.loads((skeleton / "data" / "skeleton.json").read_text(encoding="utf-8"))
    act = next(item for item in saved["acts"] if item["slug"] == NREG)
    groups: dict[int, list[dict]] = defaultdict(list)
    for article in act["articles"]:
        groups[article["code"]].append(article)
    for record in records:
        group = groups.get(record["code"], [])
        if record["headingOrdinal"] > len(group) or group[record["headingOrdinal"] - 1]["excluded"] or record["excluded"]:
            raise ParseError(f"line {record['line']}: sanction outside an article in force")


EXPECTED_LIMITS = [
    (1140, "hunting", [3]),
    (1143, "driving", [3, 10]),
    (1155, "positionsUnlisted", [6, 1]),
    (1158, "positions", [1]),
    (1170, "community", [20, 60]),
    (1173, "communityBarred", [55, 60]),
    (1182, "correctional", [2, 20]),
    (1194, "useful", [120, 360]),
    (1197, "usefulBarred", [55, 60]),
    (1206, "arrest", [15]),
    (1209, "arrestBarred", [12, 18]),
    (1218, "guardhouse", [15]),
    (1221, "guardhouseBarred", []),
]
EXPECTED_COUNTS = {"sanction": 1031, "term": 147, "limit": 13, "court": 141, "border": 3, "special": 13}
EXPECTED_TALLIES = {
    "termsByKind": {
        "arrest": 38, "community": 33, "correctional": 17, "driving": 17, "guardhouse": 25,
        "hunting": 1, "otherRight": 3, "positions": 10, "useful": 3,
    },
    "outsideLimit": [],
    "drivingYearsAboveRepeatLimit": [4461, 4671, 4671],
    "drivingRepeatedAboveRepeatLimit": [4461],
    "withoutFineOrWarning": [4380, 4449, 7872, 7878, 8541, 8547, 8553, 8568],
    "soleKind": {"useful": [8541, 8547, 8553], "arrest": [8568], "guardhouse": [7872, 7878], "driving": [4449]},
    "partOneYieldsTo": [9, 10],
    "partTwoYieldsTo": [3, 4, 5, 6, 7, 8],
    "notForCourtButOnlyPartTwoYields": [2040200],
    "forCourtButOnlyPartOneYields": [],
    "halfInCourt": [],
}


def covers(entry: dict, special: dict) -> bool:
    inside = entry["lo"] <= special["code"] <= entry["hi"]
    return inside and (not entry["parts"] or (bool(special["parts"]) and set(special["parts"]) <= set(entry["parts"])))


def touches(entry: dict, special: dict) -> bool:
    inside = entry["lo"] <= special["code"] <= entry["hi"]
    return inside and (not entry["parts"] or not special["parts"] or bool(set(special["parts"]) & set(entry["parts"])))


def terms_of(data: dict) -> list[dict]:
    return [
        {"line": s["line"], "repeatWord": s["repeatWord"], "twiceWord": s["twiceWord"], **p}
        for s in data["sanctions"]
        for p in s["penalties"]
    ]


def within(term: dict, unit: str, low: int, high: int) -> bool:
    same = term["unit"] == unit and term["lowUnit"] == unit
    return same and term["high"] <= high and (term["low"] is None or low <= term["low"])


def tallies(data: dict) -> dict:
    limit = {item["name"]: item["values"] for item in data["limits"]}
    terms = terms_of(data)
    bounds = {
        "arrest": ("day", 0, limit["arrest"][0]),
        "guardhouse": ("day", 0, limit["guardhouse"][0]),
        "community": ("hour", limit["community"][0], limit["community"][1]),
        "useful": ("hour", limit["useful"][0], limit["useful"][1]),
        "correctional": ("month", 0, limit["correctional"][0]),
        "hunting": ("year", 0, limit["hunting"][0]),
        "positions": ("year", limit["positions"][0], limit["positions"][0]),
    }
    by_kind: dict[str, int] = defaultdict(int)
    for term in terms:
        by_kind[term["kind"]] += 1
    repeat = limit["driving"][0]
    above = [t for t in terms if t["kind"] == "driving" and t["unit"] == "year" and t["high"] > repeat]
    bare = [s for s in data["sanctions"] if not s["fine"] and not s["warning"]]
    sole: dict[str, list[int]] = defaultdict(list)
    for s in bare:
        kinds = [p["kind"] for p in s["penalties"]]
        if len(kinds) == 1:
            sole[kinds[0]].append(s["line"])
    time = data["time"]
    court = data["court"]["entries"]
    one, two = time["partOne"]["yieldsTo"], time["partTwo"]["yieldsTo"]
    return {
        "termsByKind": dict(sorted(by_kind.items())),
        "outsideLimit": [t["line"] for t in terms if t["kind"] in bounds and not within(t, *bounds[t["kind"]])],
        "drivingYearsAboveRepeatLimit": [t["line"] for t in above],
        "drivingRepeatedAboveRepeatLimit": [t["line"] for t in above if t["repeatWord"] and not t["twiceWord"]],
        "withoutFineOrWarning": [s["line"] for s in bare],
        "soleKind": dict(sole),
        "partOneYieldsTo": one,
        "partTwoYieldsTo": two,
        "notForCourtButOnlyPartTwoYields": [
            s["code"] for s in time["special"] if s["part"] in two and not any(covers(e, s) for e in court)
        ],
        "forCourtButOnlyPartOneYields": [
            s["code"] for s in time["special"] if s["part"] in one and any(touches(e, s) for e in court)
        ],
        "halfInCourt": [
            s["code"] for s in time["special"] if any(covers(e, s) for e in court) != any(touches(e, s) for e in court)
        ],
    }


def check_corpus(data: dict) -> None:
    limits = [(item["line"], item["name"], item["values"]) for item in data["limits"]]
    if limits != EXPECTED_LIMITS:
        raise ParseError(f"limits changed: {limits}")
    if data["counts"] != EXPECTED_COUNTS:
        raise ParseError(f"counts changed: {data['counts']}")
    parts = sorted({s["part"] for s in data["time"]["special"]})
    yielded = sorted(data["time"]["partOne"]["yieldsTo"] + data["time"]["partTwo"]["yieldsTo"])
    if parts != yielded or len(set(yielded)) != len(yielded):
        raise ParseError(f"article 38: special parts {parts}, yielded to {yielded}")
    if data["time"]["classNamedInPart"] != [4]:
        raise ParseError("article 38: the offences related to corruption moved")
    if not any(e["lo"] <= 2040200 <= e["hi"] and not e["parts"] for e in data["border"]["entries"]):
        raise ParseError("article 222-1 no longer names article 204-2")
    if data["tallies"] != EXPECTED_TALLIES:
        raise ParseError(f"tallies changed: {data['tallies']}")


def self_test() -> None:
    soft = soften("тягне за собою позбавлення права керування транспортними засобами на строк від шести місяців до одного року.")
    assert penalties_in(soft, 0) == [{"kind": "driving", "low": 6, "lowUnit": "month", "high": 1, "unit": "year"}]
    soft = soften("тягне за собою адміністративний арешт строком до десяти діб.")
    assert penalties_in(soft, 0) == [{"kind": "arrest", "low": None, "lowUnit": "day", "high": 10, "unit": "day"}]
    try:
        penalties_in(soften("тягне за собою адміністративний арешт на два тижні."), 0)
    except ParseError:
        pass
    else:
        raise AssertionError("an unread arrest must stop the build")
    known = {(41,), (41, 1), (101,), (103,), (164, 5), (164, 8), (212, 3)}
    found = entries_in("статтями 41-1, 101-103, 164-5-164-8, частинами першою - третьою статті 212-3", known, 0)
    assert [(e["lo"], e["hi"], e["parts"]) for e in found] == [
        (410100, 410100, []), (1010000, 1030000, []), (1640500, 1640800, []), (2120300, 2120300, [1, 2, 3]),
    ]
    assert ordinal_of("дванадцятою") == 12 and ordinal_of("третя") == 3


KIND_ORDER = ["community", "useful", "correctional", "arrest", "guardhouse", "driving", "otherRight", "hunting", "positions"]


def lean_option(value: int | None) -> str:
    return "none" if value is None else f"some {value}"


def lean_bool(value: bool) -> str:
    return "true" if value else "false"


def lean_list(values: list) -> str:
    return "[" + ", ".join(str(v) for v in values) + "]"


def emit_lean(data: dict) -> str:
    limit = {item["name"]: item["values"] for item in data["limits"]}
    line_of = {item["name"]: item["line"] for item in data["limits"]}
    t = data["tallies"]
    time = data["time"]
    terms = terms_of(data)
    repeated_low = [p["low"] for s in data["sanctions"] if s["line"] in t["drivingRepeatedAboveRepeatLimit"]
                    for p in s["penalties"] if p["kind"] == "driving"]

    def entry(e: dict) -> str:
        return f"  {{ lo := {e['lo']}, hi := {e['hi']}, parts := {lean_list(e['parts'])} }},"

    def sole(kind: str) -> str:
        return (f"      (sanctions.filter (fun s => !s.fine && !s.warning && s.kinds == [.{kind}])).map (·.line) = "
                f"{lean_list(t['soleKind'][kind])}")

    lines = [
        "import KupapLimits.Basic",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000",
        "",
        "namespace KupapLimits.Generated",
        "",
        "open KupapLimits",
        "",
        f"/- Corpus commit `{data['corpusCommit']}`. -/",
        "",
        f"/-- Article 30 part 1, line {line_of['hunting']}. -/",
        f"def huntingYears : Nat := {limit['hunting'][0]}",
        f"/-- Article 30 part 2, line {line_of['driving']}: for a gross or repeated breach, and for a systematic one. -/",
        f"def drivingRepeatYears : Nat := {limit['driving'][0]}",
        f"def drivingSystematicYears : Nat := {limit['driving'][1]}",
        f"/-- Article 30 part 7, line {line_of['positions']}. -/",
        f"def positionsYears : Nat := {limit['positions'][0]}",
        f"/-- Article 30-1 part 2, line {line_of['community']}. -/",
        f"def communityLow : Nat := {limit['community'][0]}",
        f"def communityHigh : Nat := {limit['community'][1]}",
        f"/-- Article 31 part 1, line {line_of['correctional']}. -/",
        f"def correctionalMonths : Nat := {limit['correctional'][0]}",
        f"def correctionalPercent : Nat := {limit['correctional'][1]}",
        f"/-- Article 31-1 part 2, line {line_of['useful']}. -/",
        f"def usefulLow : Nat := {limit['useful'][0]}",
        f"def usefulHigh : Nat := {limit['useful'][1]}",
        f"/-- Article 32 part 1, line {line_of['arrest']}. -/",
        f"def arrestDays : Nat := {limit['arrest'][0]}",
        f"/-- Article 32-1 part 1, line {line_of['guardhouse']}. -/",
        f"def guardhouseDays : Nat := {limit['guardhouse'][0]}",
        "",
        f"/-- To whom a kind is not applied: lines {line_of['communityBarred']} and {line_of['usefulBarred']} (the two lines",
        f"write the same ages) and line {line_of['arrestBarred']}. -/",
        f"def bars : Bars := {{ womanOver := {limit['usefulBarred'][0]}, manOver := {limit['usefulBarred'][1]}, "
        f"childUnder := {limit['arrestBarred'][0]}, adultAt := {limit['arrestBarred'][1]} }}",
        "",
        "/-- Every sanction of the Special Part: does it set a fine, a warning, and which other kinds. -/",
        "def sanctions : List Sanction := [",
        *[
            f"  {{ line := {s['line']}, fine := {lean_bool(s['fine'])}, warning := {lean_bool(s['warning'])}, "
            f"kinds := [{', '.join('.' + p['kind'] for p in s['penalties'])}] }},"
            for s in data["sanctions"]
        ],
        "]",
        "",
        "/-- Every term a sanction writes, in the unit the sanction writes. `repeated` and `twice`: the",
        "disposition before the sanction has the word «повторн…» or «двічі». -/",
        "def terms : List Term := [",
        *[
            f"  {{ line := {x['line']}, kind := .{x['kind']}, low := {lean_option(x['low'])}, lowUnit := .{x['lowUnit']}, "
            f"high := {x['high']}, unit := .{x['unit']}, repeated := {lean_bool(x['repeatWord'])}, twice := {lean_bool(x['twiceWord'])} }},"
            for x in terms
        ],
        "]",
        "",
        f"/-- Article 221, line {data['court']['line']}: the articles a court hears. -/",
        "def court : List Entry := [",
        *[entry(e) for e in data["court"]["entries"]],
        "]",
        "",
        f"/-- Article 222-1, line {data['border']['line']}: the articles the border service hears. -/",
        "def border : List Entry := [",
        *[entry(e) for e in data["border"]["entries"]],
        "]",
        "",
        "/-- Article 38: the articles its special parts name. -/",
        "def special : List Special := [",
        *[
            f"  {{ part := {s['part']}, line := {s['line']}, code := {s['code']}, parts := {lean_list(s['parts'])} }},"
            for s in time["special"]
        ],
        "]",
        "",
        f"/-- Article 38 part 1, line {time['partOne']['line']}: the rule for cases a court does not hear yields to these parts. -/",
        f"def partOneYieldsTo : List Nat := {lean_list(time['partOne']['yieldsTo'])}",
        f"/-- Article 38 part 2, line {time['partTwo']['line']}: the rule for cases a court hears yields to these parts. -/",
        f"def partTwoYieldsTo : List Nat := {lean_list(time['partTwo']['yieldsTo'])}",
        "",
        f"theorem sanction_count : sanctions.length = {len(data['sanctions'])} := rfl",
        f"theorem term_count : terms.length = {len(terms)} := rfl",
        "",
        "/-- Every term of these kinds is written in the unit of its limit and stays within it. -/",
        "theorem terms_within_limits :",
        "    (terms.filter (·.kind == .arrest)).all (·.within .day 0 arrestDays) = true ∧",
        "      (terms.filter (·.kind == .guardhouse)).all (·.within .day 0 guardhouseDays) = true ∧",
        "      (terms.filter (·.kind == .community)).all (·.within .hour communityLow communityHigh) = true ∧",
        "      (terms.filter (·.kind == .useful)).all (·.within .hour usefulLow usefulHigh) = true ∧",
        "      (terms.filter (·.kind == .correctional)).all (·.within .month 0 correctionalMonths) = true ∧",
        "      (terms.filter (·.kind == .hunting)).all (·.within .year 0 huntingYears) = true ∧",
        "      (terms.filter (·.kind == .positions)).all (·.within .year positionsYears positionsYears) = true := by",
        "  decide",
        "",
        "/-- Driving bans written in years. None is above the limit for a systematic breach. The",
        "lines whose ban is above the limit for a repeated breach, and those of them whose",
        "disposition says «повторн…» and does not say «двічі». -/",
        "theorem driving_bans :",
        f"    (terms.filter (·.kind == .driving)).length = {t['termsByKind']['driving']} ∧",
        "      (terms.filter (fun x => x.kind == .driving && x.unit == .year)).all",
        "          (fun x => decide (x.high ≤ drivingSystematicYears)) = true ∧",
        "      ((terms.filter (fun x => x.kind == .driving && x.unit == .year && decide (drivingRepeatYears < x.high))).map",
        f"          (·.line) = {lean_list(t['drivingYearsAboveRepeatLimit'])}) ∧",
        "      ((terms.filter (fun x => x.kind == .driving && x.unit == .year && decide (drivingRepeatYears < x.high) &&",
        f"          x.repeated && !x.twice)).map (·.line) = {lean_list(t['drivingRepeatedAboveRepeatLimit'])}) := by",
        "  decide",
        "",
        "/-- The ban for a repeated breach starts above the limit: the whole range is outside it. -/",
        "theorem repeated_ban_starts_above_the_limit :",
        "    (terms.filter (fun x => x.kind == .driving && x.unit == .year && x.repeated && !x.twice &&",
        f"        decide (drivingRepeatYears < x.high))).map (·.low) = {lean_list([f'some {v}' for v in repeated_low])} ∧",
        f"      drivingRepeatYears < {min(repeated_low)} := by",
        "  decide",
        "",
        "/-- The sanctions that set neither a fine nor a warning. -/",
        "theorem without_fine_or_warning :",
        f"    (sanctions.filter (fun s => !s.fine && !s.warning)).map (·.line) = {lean_list(t['withoutFineOrWarning'])} := by",
        "  decide",
        "",
        "/-- Of them, the sanctions that set one kind only. -/",
        "theorem sole_kind :",
        "    " + sole("useful").strip() + " ∧",
        sole("arrest") + " ∧",
        sole("guardhouse") + " ∧",
        sole("driving") + " := by",
        "  decide",
        "",
        "/-- A woman of thirty with a child of five: socially useful works may be imposed, arrest may not. -/",
        "theorem mother_of_a_small_child :",
        "    let p : Person := { age := 30, female := true, pregnant := false, disabled := false, youngestChild := some 5 }",
        "    barred bars .useful p = false ∧ barred bars .arrest p = true := by",
        "  decide",
        "",
        "/-- A man of sixty-one: socially useful works may not be imposed. -/",
        "theorem man_past_the_age :",
        "    let p : Person := { age := 61, female := false, pregnant := false, disabled := false, youngestChild := none }",
        "    barred bars .useful p = true := by",
        "  decide",
        "",
        "/-- Every special part of article 38 is yielded to by exactly one of the two general rules. -/",
        "theorem special_parts_yielded_to_once :",
        "    special.all (fun s => partOneYieldsTo.contains s.part != partTwoYieldsTo.contains s.part) = true := by",
        "  decide",
        "",
        "/-- No article of a special part is heard by a court in some of the named parts only. -/",
        "theorem no_special_rule_is_half_in_court :",
        "    special.all (fun s => listed court s == touched court s) = true := by",
        "  decide",
        "",
        "/-- Articles of the special parts to which only the court rule yields, yet which article 221",
        "does not give to a court: the rule of part 1 has no exception for them. -/",
        "theorem not_for_court_yet_only_the_court_rule_yields :",
        "    (special.filter (fun s => partTwoYieldsTo.contains s.part && !listed court s)).map (·.code) =",
        f"      {lean_list(t['notForCourtButOnlyPartTwoYields'])} := by",
        "  decide",
        "",
        "/-- The converse: articles to which only the rule of part 1 yields, yet which a court hears. -/",
        "theorem for_court_yet_only_the_other_rule_yields :",
        "    (special.filter (fun s => partOneYieldsTo.contains s.part && touched court s)).map (·.code) =",
        f"      {lean_list(t['forCourtButOnlyPartOneYields'])} := by",
        "  decide",
        "",
        "/-- Article 222-1 gives every such article to the border service. -/",
        "theorem border_service_hears_them :",
        "    (special.filter (fun s => partTwoYieldsTo.contains s.part && !listed court s)).all (listed border) = true := by",
        "  decide",
        "",
        "end KupapLimits.Generated",
        "",
    ]
    return "\n".join(lines)


def build(corpus: Path, skeleton: Path) -> dict:
    self_test()
    if git_head(corpus) != CORPUS_COMMIT:
        raise SystemExit("source-of-truth HEAD is not the pinned commit")
    if git_head(skeleton) != SKELETON_COMMIT:
        raise SystemExit("skeleton HEAD is not the pinned commit")
    act = corpus / "acts" / NREG
    meta = json.loads((act / "meta.json").read_text(encoding="utf-8"))
    if sha256(act / "source.htm") != SOURCE_SHA256 or meta["sha256"] != SOURCE_SHA256:
        raise SystemExit("source.htm hash does not match the pin")
    if meta["nreg"] != NREG or meta["edition_date"] != EDITION_DATE:
        raise SystemExit("meta.json does not match the pin")
    text_path = act / "text.md"
    parsed = walk(text_path.read_text(encoding="utf-8").splitlines())
    if parsed["headings"] != EXPECTED_ARTICLES:
        raise ParseError(f"heading count {parsed['headings']}")
    data = {
        "corpusCommit": CORPUS_COMMIT,
        "skeletonCommit": SKELETON_COMMIT,
        "nreg": NREG,
        "editionDate": EDITION_DATE,
        "sourceSha256": SOURCE_SHA256,
        "textSha256": sha256(text_path),
        "articleCount": parsed["headings"],
        "limits": parsed["limits"],
        "sanctions": parsed["sanctions"],
        "time": parsed["time"],
        "court": parsed["court"],
        "border": parsed["border"],
    }
    data["counts"] = {
        "sanction": len(data["sanctions"]),
        "term": len(terms_of(data)),
        "limit": len(data["limits"]),
        "court": len(data["court"]["entries"]),
        "border": len(data["border"]["entries"]),
        "special": len(data["time"]["special"]),
    }
    check_against_skeleton(
        data["limits"] + [data["time"]["partOne"], data["time"]["partTwo"], data["court"], data["border"]], skeleton
    )
    check_sanctions_against_skeleton(data["sanctions"], skeleton)
    data["tallies"] = tallies(data)
    check_corpus(data)
    return data


def write_outputs(data: dict) -> None:
    data_path = ROOT / "data" / "limits.json"
    lean_path = ROOT / "KupapLimits" / "Generated.lean"
    data_path.parent.mkdir(parents=True, exist_ok=True)
    data_path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    lean_path.write_text(emit_lean(data), encoding="utf-8")


def main() -> None:
    corpus = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_CORPUS
    skeleton = Path(sys.argv[2]) if len(sys.argv) > 2 else DEFAULT_SKELETON
    data = build(corpus, skeleton)
    write_outputs(data)
    print(data["counts"])


if __name__ == "__main__":
    main()
