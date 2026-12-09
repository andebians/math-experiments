#!/usr/bin/env python3
"""Audit: every declaration that is visible in the text of the twelve sources exists in the compiled
environment with the expected kind (nothing is hidden in a comment, after `#exit`, etc.).
The environment listing is the one printed by Scratch1.lean (Scratch1.out)."""
import re, sys
env = {}
for line in open('Scratch1.out', encoding='utf-8'):
    m = re.match(r'^\s*\[?(theorem|def|inductive|ctor|rec|PARTIAL def|axiom|opaque) (GridHP[^\s,\]]*)', line)
    if m:
        env.setdefault(m.group(2), m.group(1))
print(len(env), "named GridHP constants listed in Scratch1.out")
mods = ['Upper', 'ListModel', 'Reps', 'RepChain', 'EFib', 'Pairs', 'ClassPath', 'Doubling', 'Exists',
        'TwoOdd', 'Main', 'Extremal']
total = 0; missing = []; kinds = {}
for mod in mods:
    src = open(f'../../lean/full/GridHP/{mod}.lean', encoding='utf-8').read()
    # remove block comments (nested) and line comments
    out = []; depth = 0; i = 0
    while i < len(src):
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if src.startswith('-/', i) and depth > 0:
            depth -= 1; i += 2; continue
        if depth == 0:
            out.append(src[i])
        elif src[i] == '\n':
            out.append('\n')
        i += 1
    assert depth == 0, ("unterminated comment", mod)
    code = re.sub(r'--[^\n]*', '', ''.join(out))
    ns = []
    for line in code.split('\n'):
        m = re.match(r'^namespace\s+(\S+)', line)
        if m:
            ns.append(m.group(1)); continue
        m = re.match(r'^end\s+(\S+)\s*$', line)
        if m and ns and ns[-1] == m.group(1):
            ns.pop(); continue
        m = re.match(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)*(theorem|lemma|def|abbrev|structure|inductive|instance|axiom|opaque|example)\s+([^\s:({\[]+)', line)
        if m:
            kind, name = m.groups()
            fq = '.'.join(ns + [name])
            total += 1
            kinds[kind] = kinds.get(kind, 0) + 1
            want = {'theorem': 'theorem', 'lemma': 'theorem', 'def': 'def', 'abbrev': 'def',
                    'structure': 'inductive', 'inductive': 'inductive'}.get(kind, '?')
            if fq not in env:
                missing.append((mod, kind, fq, 'NOT IN ENVIRONMENT'))
            elif env[fq] != want:
                missing.append((mod, kind, fq, 'kind in environment: ' + env[fq]))
    assert not ns, ("namespace not closed", mod, ns)
    if '#exit' in code: print("#exit in", mod)
print(total, "declarations in the text of the 12 sources, by keyword:", kinds)
print("declarations of the text that are missing in the environment or have another kind:", missing)
textnames = None
