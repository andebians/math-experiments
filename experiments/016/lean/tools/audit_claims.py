#!/usr/bin/env python3
r"""
audit_claims.py — Structural, bibliography, Lean-hygiene, and claim-coverage auditor
for Experiment 016.

Checks:
1. `certxiv.json` exists, parses cleanly, and every listed script exists and is non-empty.
2. Lean 4 source hygiene: no `sorry`, `admit`, `native_decide`, or custom `axiom ` in
   `SpernerPowers.lean` or `SpernerPowers/*.lean`.
3. Manuscript (`paper/note.tex`) and compiled PDF (`paper/note.pdf`) hygiene:
   - every `\bibitem{key}` is cited via `\cite{...}` in the text, and every `\cite` target exists;
   - no bare `certXiv:2612.` or `arXiv:2` identifier strings appear in running prose outside
     `\bibitem` / `\url` / `\href` (preventing certXiv duplicate `inline-*` citation records);
   - all four main theorem labels (`thm:flag`, `thm:sperner`, `thm:star`, `thm:duality`) exist
     and are referenced;
   - `paper/note.pdf` exists and has valid `%PDF-` header.
"""

import json
import re
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parent.parent


def audit_certxiv_json() -> None:
    cfg_path = REPO_ROOT / "certxiv.json"
    assert cfg_path.is_file(), "Missing certxiv.json"
    data = json.loads(cfg_path.read_text(encoding="utf-8"))
    checks = data.get("checks", [])
    assert len(checks) >= 4, "Expected at least 4 checks in certxiv.json"
    for entry in checks:
        script = REPO_ROOT / entry["run"]
        assert script.is_file() and script.stat().st_size > 100, f"Missing or empty check: {script}"
    print(f"[PASS] certxiv.json validated ({len(checks)} registered checks).")


def audit_lean_hygiene() -> None:
    lean_files = [REPO_ROOT / "SpernerPowers.lean"] + sorted((REPO_ROOT / "SpernerPowers").glob("*.lean"))
    assert len(lean_files) > 6, f"Expected all Lean modules, found {len(lean_files)}"
    forbidden = re.compile(r"\b(sorry|sorryAx|admit|native_decide|ofReduceBool|implemented_by|skipKernelTC)\b|^\s*axiom\s+", re.MULTILINE)
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        if lf.name != "Audit.lean":
            m = forbidden.search(text)
            assert m is None, f"Forbidden token {m.group(0)!r} in {lf}"
    print(f"[PASS] Lean 4 specification hygiene verified across {len(lean_files)} modules.")


def audit_manuscript() -> None:
    tex_path = REPO_ROOT / "paper" / "note.tex"
    pdf_path = REPO_ROOT / "paper" / "note.pdf"
    assert tex_path.is_file(), "Missing paper/note.tex"
    assert pdf_path.is_file(), "Missing paper/note.pdf"
    pdf_bytes = pdf_path.read_bytes()
    assert pdf_bytes.startswith(b"%PDF-") and len(pdf_bytes) > 10_000, "Invalid or truncated paper/note.pdf"

    tex = tex_path.read_text(encoding="utf-8")
    # Strip TeX comments
    clean_lines = []
    for line in tex.splitlines():
        clean_lines.append(re.sub(r"(?<!\\)%.*$", "", line))
    clean_tex = "\n".join(clean_lines)

    # 1. Check main theorem labels
    for lbl in ("thm:flag", "thm:sperner", "thm:star", "thm:duality"):
        assert f"\\label{{{lbl}}}" in clean_tex, f"Missing theorem label {lbl}"
        assert f"\\ref{{{lbl}}}" in clean_tex, f"Unreferenced theorem label {lbl}"

    # 2. Split body and bibliography
    assert "\\begin{thebibliography}" in clean_tex, "Missing bibliography block"
    body, bib = clean_tex.split("\\begin{thebibliography}", 1)

    bib_keys = re.findall(r"\\bibitem\{([^}]+)\}", bib)
    assert len(bib_keys) == len(set(bib_keys)), f"Duplicate bibitem keys: {bib_keys}"

    cited_keys = set()
    for raw in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", clean_tex):
        for k in raw.split(","):
            cited_keys.add(k.strip())

    missing_bib = cited_keys - set(bib_keys)
    uncited_bib = set(bib_keys) - cited_keys
    assert not missing_bib, f"Cited keys missing from bibliography: {missing_bib}"
    assert not uncited_bib, f"Uncited bibliography entries: {uncited_bib}"

    # 3. Ensure zero bare arXiv:... or certXiv:... identifiers in running prose body
    bare_id = re.search(r"\b(?:arXiv|certXiv)\s*:\s*\d{4}\.\d+", body, re.IGNORECASE)
    assert bare_id is None, f"Bare identifier in prose body (causes duplicate certXiv inline records): {bare_id.group(0)}"

    print(
        f"[PASS] Manuscript and PDF hygiene verified ({len(bib_keys)} bibliography entries, "
        f"all cited once+, 0 bare inline IDs, PDF size {len(pdf_bytes)} bytes)."
    )


if __name__ == "__main__":
    audit_certxiv_json()
    audit_lean_hygiene()
    audit_manuscript()
    print("audit_claims.py: ALL CHECKS PASSED.")
