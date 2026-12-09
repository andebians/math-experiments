#!/usr/bin/env python3
"""Scan Lean sources for constructs that would weaken a proof or change the meaning of a statement.

This scan is a convenience, not a proof of anything: it reads the source text, and source text
can be written so as to evade a scan.  The authoritative checks are the axiom audit over all
constants of the package (tools/AxiomAudit.lean) and the kernel replays (tools/ConeReplay.lean
and leanchecker), which look at the compiled declarations and not at the source.

Comments (nested /- -/ blocks, -- lines), string literals and the character literal '"' are
blanked first, so that prose such as "stated there with `sorry`" does not trigger.

* A token of FORBIDDEN anywhere in the remaining text is an error.
* A token of RESTRICTED (commands that change options, notation, attributes or instances) is an
  error unless the whole source line is one of the lines listed in ALLOWED; the allowed
  occurrences are printed.

Exit status 1 if an error is found.
"""
import re
import sys

FORBIDDEN = ["sorry", "sorryAx", "admit", "native_decide", "native", "axiom", "unsafe",
             "implemented_by", "extern", "opaque", "ofReduceBool", "reduceBool", "reduceNat",
             "trustCompiler", "elab", "elab_rules", "macro", "macro_rules", "syntax",
             "declare_syntax_cat", "run_cmd", "run_elab", "run_meta", "initialize",
             "builtin_initialize", "csimp", "skipKernelTC", "partial", "addDecl",
             "addAndCompile", "evalExpr", "unif_hint", "bv_decide", "#eval", "#exit"]
RESTRICTED = ["set_option", "notation", "notation3", "infix", "infixl", "infixr", "prefix",
              "postfix", "attribute", "instance", "binder_predicate"]
ALLOWED = [
    "set_option autoImplicit false",
    # the option that the announced file Statements/BombieriLangHeights.lean sets itself
    "set_option maxSynthPendingDepth 3",
    'local notation "Kxy" => FractionRing (MvPolynomial (Fin 2) ℂ)',
    'local notation "Lxy" => AlgebraicClosure (FractionRing (MvPolynomial (Fin 2) ℂ))',
    "attribute [instance] FibreData.fintypePt FibreData.decEqPt",
]


def strip(src):
    """blank comments and literals; newlines are kept, so line numbers stay correct"""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if src[i] == "\n":
                out.append("\n")
            i += 1
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        elif src.startswith("'\"'", i):
            i += 3
        elif src.startswith("'\\\"'", i):
            i += 4
        elif src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                if src[i] == "\n":
                    out.append("\n")
                i += 2 if src[i] == "\\" else 1
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def hit(tok, line):
    return re.search(r"(?<![A-Za-z0-9_])" + re.escape(tok) + r"(?![A-Za-z0-9_])", line)


bad, allowed = 0, []
for path in sys.argv[1:]:
    raw = open(path, encoding="utf-8").read()
    code = strip(raw).split("\n")
    orig = raw.split("\n")
    if len(code) != len(orig):
        print("%s: internal error, line count changed by stripping" % path)
        bad += 1
        continue
    for ln, line in enumerate(code, 1):
        for tok in FORBIDDEN:
            if hit(tok, line):
                print("%s:%d: forbidden token `%s`: %s" % (path, ln, tok, orig[ln - 1].strip()))
                bad += 1
        for tok in RESTRICTED:
            if hit(tok, line):
                if orig[ln - 1].strip() in ALLOWED:
                    allowed.append("%s:%d: %s" % (path, ln, orig[ln - 1].strip()))
                else:
                    print("%s:%d: restricted token `%s` in a line that is not listed as allowed: %s"
                          % (path, ln, tok, orig[ln - 1].strip()))
                    bad += 1
print("allowed occurrences of restricted commands (options, notation, attributes):")
for a in sorted(set(allowed)):
    print("  " + a)
print("scanned %d file(s): %s" % (len(sys.argv) - 1, "no forbidden constructs" if not bad
                                   else "%d hit(s)" % bad))
sys.exit(1 if bad else 0)
