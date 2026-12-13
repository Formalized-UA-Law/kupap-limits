#!/usr/bin/env python3
"""Check the limits slice against the pinned corpus and skeleton.

Re-parses ``text.md``, compares the result with ``data/limits.json`` and
``KupapLimits/Generated.lean``, and checks the SHA-256 of ``source.htm``.
The numeric proofs are ``lake build``. Every theorem is then checked with
``#print axioms``.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_limits as limits


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREM_NAME = re.compile(r"^theorem\s+([A-Za-z0-9_'.]+)")
NAMESPACE_OPEN = re.compile(r"^namespace\s+(\S+)\s*$")
NAMESPACE_END = re.compile(r"^end(?:\s+\S+)?\s*$")
NO_AXIOMS = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")
HAS_AXIOMS = re.compile(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$")


def lean_theorem_names(path: Path, text: str) -> list[str]:
    stack: list[str] = []
    names: list[str] = []
    in_block = False
    for lineno, line in enumerate(text.splitlines(), start=1):
        if in_block:
            if "-/" in line:
                in_block = False
            continue
        stripped = line.strip()
        if stripped.startswith("/-"):
            if "-/" not in stripped[2:]:
                in_block = True
            continue
        if stripped.startswith("--"):
            continue
        opened = NAMESPACE_OPEN.match(line)
        if opened:
            stack.append(opened.group(1))
            continue
        if NAMESPACE_END.match(line):
            if not stack:
                raise SystemExit(f"unbalanced end in {path}:{lineno}")
            stack.pop()
            continue
        found = THEOREM_NAME.match(line)
        if found:
            names.append(".".join(stack + [found.group(1)]))
    if stack:
        raise SystemExit(f"unbalanced namespace in {path}")
    return names


def audit_axioms(root: Path, module: str, paths: list[Path]) -> None:
    names: list[str] = []
    for path in paths:
        text = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|native_decide)\b", text):
            raise SystemExit(f"sorry, admit, or native_decide in {path}")
        if re.search(r"(?m)^axiom\s+", text):
            raise SystemExit(f"axiom in {path}")
        names.extend(lean_theorem_names(path, text))
    if len(names) != len(set(names)):
        raise SystemExit("duplicate theorem name")
    if not names:
        raise SystemExit("no theorems to audit")
    script = "import " + module + "\n" + "\n".join(
        f"#print axioms {name}" for name in names
    ) + "\n"
    handle = tempfile.NamedTemporaryFile(
        "w", suffix=".lean", delete=False, encoding="utf-8"
    )
    handle.write(script)
    handle.close()
    audit_path = Path(handle.name)
    env = os.environ.copy()
    elan = str(Path.home() / ".elan" / "bin")
    env["PATH"] = elan + os.pathsep + env.get("PATH", "")
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(audit_path)],
            cwd=root,
            env=env,
            capture_output=True,
            text=True,
            timeout=900,
        )
    finally:
        audit_path.unlink(missing_ok=True)
        Path(str(audit_path) + ".olean").unlink(missing_ok=True)
    if proc.returncode != 0:
        raise SystemExit("axiom audit failed\n" + proc.stdout + proc.stderr)
    found: dict[str, list[str]] = {}
    for line in proc.stdout.splitlines():
        plain = NO_AXIOMS.match(line.strip())
        if plain:
            found[plain.group(1)] = []
            continue
        listed = HAS_AXIOMS.match(line.strip())
        if listed:
            raw = listed.group(2).strip()
            axioms = [] if raw == "" else [part.strip() for part in raw.split(",")]
            found[listed.group(1)] = axioms
    missing = [name for name in names if name not in found]
    if missing:
        raise SystemExit("axiom audit missed " + ", ".join(missing))
    for name in names:
        extra = [item for item in found[name] if item not in ALLOWED_AXIOMS]
        if extra:
            raise SystemExit(f"{name} depends on {', '.join(extra)}")
    print(f"axioms ok: {len(names)} theorems")


def main() -> None:
    corpus = Path(sys.argv[1]) if len(sys.argv) > 1 else limits.DEFAULT_CORPUS
    skeleton = Path(sys.argv[2]) if len(sys.argv) > 2 else limits.DEFAULT_SKELETON
    fresh = limits.build(corpus, skeleton)
    saved_path = limits.ROOT / "data" / "limits.json"
    saved = limits.json.loads(saved_path.read_text(encoding="utf-8"))
    if fresh != saved:
        raise SystemExit("data/limits.json does not match a fresh parse")
    generated_path = limits.ROOT / "KupapLimits" / "Generated.lean"
    if limits.emit_lean(fresh) != generated_path.read_text(encoding="utf-8"):
        raise SystemExit("KupapLimits/Generated.lean does not match a fresh parse")
    paths = list((limits.ROOT / "KupapLimits").rglob("*.lean"))
    paths.append(limits.ROOT / "KupapLimits.lean")
    audit_axioms(limits.ROOT, "KupapLimits", paths)
    print("verify ok")
    print(fresh["corpusCommit"])
    print(fresh["counts"])


if __name__ == "__main__":
    main()
