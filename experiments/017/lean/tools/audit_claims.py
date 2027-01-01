#!/usr/bin/env python3
r"""Consistency of the article, the README and the Lean sources.

1. `certxiv.json` is valid and lists existing files.
2. No Lean file contains `sorry`, `admit`, `native_decide`, an axiom or a way around the kernel.
3. Every theorem of `DistanceCurves.lean` is listed in `DistanceCurves/Audit.lean` and in the table
   of the article, and the article names no other theorem of that file.
4. Every Lean name printed in the article is declared in the package. The README names all theorems
   of `DistanceCurves.lean`, and the modules in its table exist.
5. The statement of Theorem 1(a) printed in the article and in the README is the one in
   `DistanceCurves.lean`.
6. The numbered statements in `DistanceCurves/Steps.lean` have the numbers of the article.
7. In the article every bibliography entry is cited, every citation has an entry, every label used
   exists, and no bare arXiv or certXiv number stands outside the bibliography.

Python 3, standard library only. This program reads text; it does not replace the Lean build.
"""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def read(*parts):
    return ROOT.joinpath(*parts).read_text(encoding="utf-8")


def lean_files():
    return [ROOT / "DistanceCurves.lean"] + sorted((ROOT / "DistanceCurves").rglob("*.lean"))


def strip_comments(text):
    """Remove Lean comments (nested block comments and line comments)."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def check_config():
    data = json.loads(read("certxiv.json"))
    assert set(data) <= {"checks", "lean", "requirements"}
    assert 1 <= len(data["checks"]) <= 12
    for entry in data["checks"]:
        assert ROOT.joinpath(entry["run"]).is_file(), entry["run"]
    print(f"[ok] certxiv.json: {len(data['checks'])} checks")


def check_lean_text():
    bad = re.compile(r"\b(sorry|sorryAx|admit|native_decide|bv_decide|ofReduceBool|trustCompiler|"
                     r"implemented_by|extern|unsafe|skipKernelTC|csimp)\b|^\s*axiom\b|\bdebug\.", re.M)
    files = lean_files()
    assert len(files) > 20
    for f in files:
        hit = bad.search(strip_comments(f.read_text(encoding="utf-8")))
        assert hit is None, f"{hit.group(0)!r} in {f.relative_to(ROOT)}"
    print(f"[ok] {len(files)} Lean files without sorry, own axioms or kernel bypass")


def declared_names():
    """Names declared in the package, with namespaces resolved for the constructs used here."""
    names = set()
    decl = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|local)\s+)*"
                      r"(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s:({\[]+)")
    for f in lean_files():
        stack = []
        for line in strip_comments(f.read_text(encoding="utf-8")).split("\n"):
            m = re.match(r"^namespace\s+(\S+)", line)
            if m:
                stack.append(("ns", m.group(1)))
                continue
            if re.match(r"^(?:noncomputable\s+)?section\b", line):
                stack.append(("sec", ""))
                continue
            if re.match(r"^end\b", line):
                stack.pop()
                continue
            m = decl.match(line)
            if m:
                prefix = ".".join(n for k, n in stack if k == "ns")
                names.add(f"{prefix}.{m.group(1)}" if prefix else m.group(1))
        # an anonymous section may stay open until the end of the file
        assert all(kind == "sec" for kind, _ in stack), f"open namespace in {f}"
    return names


def paper_theorems():
    return re.findall(r"^theorem (\S+)", read("DistanceCurves.lean"), re.M)


def find(name, names):
    """A printed name may omit the namespace."""
    return any(n == name or n.endswith("." + name) for n in names)


def statement(name):
    text = read("DistanceCurves.lean")
    start = text.index(f"theorem {name} ")
    return " ".join(text[start:text.index(":=", start)].split())


SYMBOLS = {r"\(\le\)": "≤", r"\(\to\)": "→", r"\(\C\)": "ℂ", r"\(\R\)": "ℝ", r"\(\neg\)": "¬",
           r"\(\subseteq\)": "⊆", r"\(\leftrightarrow\)": "↔", r"\(\exists\)": "∃",
           r"\(\Gamma\)": "Γ", r"\(\land\)": "∧", r"\(\forall\)": "∀"}


def check_names_and_statements():
    names, tex, readme = declared_names(), read("paper", "note.tex"), read("README.md")
    theorems = paper_theorems()
    audit = re.findall(r"^#print axioms DistanceCurves\.Paper\.(\S+)$", read("DistanceCurves", "Audit.lean"), re.M)
    assert sorted(audit) == sorted(theorems), "Audit.lean does not match DistanceCurves.lean"
    printed = re.findall(r"\\lean\{([A-Za-z_][\w.]*)\}", tex)
    for name in printed:
        assert find(name, names), f"article: {name} is not declared"
    for name in theorems:
        assert name in printed, f"article: {name} is missing"
    for name in printed:
        assert not name.startswith("theorem_") or name in theorems, name
    in_readme = set(re.findall(r"`(theorem_\w+)`", readme))
    assert in_readme == set(theorems), f"README: {sorted(in_readme ^ set(theorems))}"
    table = readme[readme.index("## Modules"):readme.index("## Checking")]
    for row in re.findall(r"^\| (`[^|]*) \|", table, re.M):
        for module in re.findall(r"`([\w.]+)`", row):
            path = ROOT / "DistanceCurves" / (module.replace(".", "/") + ".lean")
            assert path.is_file(), f"README: module {module}"
    listing = re.search(r"\\begin\{alltt\}(.*?)\\end\{alltt\}", tex, re.S).group(1)
    for a, b in SYMBOLS.items():
        listing = listing.replace(a, b)
    assert " ".join(listing.split()) == statement("theorem_1a"), "article: listing of Theorem 1(a)"
    blocks = re.findall(r"```lean\n(.*?)```", readme, re.S)
    assert any(statement("theorem_1a") == " ".join(b.split()) for b in blocks), "README: listing of Theorem 1(a)"
    print(f"[ok] {len(theorems)} theorems of the article in DistanceCurves.lean; "
          f"{len(set(printed))} printed names declared; printed statements agree")


def check_numbers():
    """Names such as lemma_4_2 in DistanceCurves/Steps.lean carry the numbers of the article."""
    section, count, numbers = 0, 0, set()
    for kind in re.findall(r"^\\(section|begin\{(?:lemma|proposition|remark)\})",
                           read("paper", "note.tex"), re.M):
        if kind == "section":
            section, count = section + 1, 0
        else:
            count += 1
            numbers.add(f"{kind[6:-1]}_{section}_{count}")
    steps = re.findall(r"^theorem ((?:lemma|proposition)_\d+_\d+)\b", read("DistanceCurves", "Steps.lean"), re.M)
    assert len(steps) == 7 and set(steps) <= numbers, sorted(set(steps) - numbers)
    print(f"[ok] {len(steps)} numbered statements in DistanceCurves/Steps.lean match the article")


def check_article():
    tex = re.sub(r"(?<!\\)%.*", "", read("paper", "note.tex"))
    body, bib = tex.split(r"\begin{thebibliography}", 1)
    keys = re.findall(r"\\bibitem\{([^}]+)\}", bib)
    cited = {k.strip() for c in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body) for k in c.split(",")}
    assert len(keys) == len(set(keys)) and set(keys) == cited, sorted(set(keys) ^ cited)
    labels = re.findall(r"\\label\{([^}]+)\}", body)
    used = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", body))
    assert len(labels) == len(set(labels)) and used <= set(labels), sorted(used - set(labels))
    bare = re.search(r"\b(?:arXiv|certXiv)\s*:\s*\d{4}\.\d+", body, re.I)
    assert bare is None, bare and bare.group(0)
    pdf = ROOT.joinpath("paper", "note.pdf").read_bytes()
    assert pdf.startswith(b"%PDF-") and len(pdf) > 50_000
    print(f"[ok] article: {len(keys)} references, all cited; {len(labels)} labels")


if __name__ == "__main__":
    check_config()
    check_lean_text()
    check_names_and_statements()
    check_numbers()
    check_article()
    print("all checks passed")
