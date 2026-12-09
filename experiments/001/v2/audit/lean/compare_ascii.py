#!/usr/bin/env python3
"""Audit: token-by-token comparison of the verbatim Lean blocks of Section 8 of the note with the
Lean sources (after ASCII transliteration of the unicode symbols).  Version for the revised note (08:37 and later),
which displays 10 definitions/binders and 4 theorems."""
import hashlib, re, difflib

texb = open('../../paper/gridhp.tex', 'rb').read()
print("note sha256:", hashlib.sha256(texb).hexdigest())
tex = texb.decode('utf-8')
blocks = re.findall(r'\\begin\{verbatim\}\n(.*?)\\end\{verbatim\}', tex, flags=re.S)
print(len(blocks), "verbatim blocks in the note")
note_text = '\n'.join(blocks)

src = {m: open(f'../../lean/full/GridHP/{m}.lean', encoding='utf-8').read() for m in ['Upper', 'Main', 'Extremal']}

TRANS = [('ℕ', 'N'), ('ℤ', 'Z'), ('∑', 'sum'), ('∏', 'prod'), ('∧', '/\\'), ('∃', 'exists'), ('∀', 'forall'),
         ('→', '->'), ('↔', '<->'), ('≤', '<='), ('≠', '!='), ('¬', 'Not')]

def translit(s):
    for a, b in TRANS:
        s = s.replace(a, ' ' + b + ' ')
    return s

def toks(s):
    return re.findall(r"[A-Za-z_][A-Za-z_0-9.']*|\d+|<->|->|<=|!=|/\\|:=|=>|&&|[^\sA-Za-z_0-9]", s)

def grab(text, start, stop):
    i = text.index(start)
    assert text.count(start) == 1, ("start not unique", start, text.count(start))
    j = text.index(stop, i)
    return i, text[i:j]

def lineno(text, pos):
    return text.count('\n', 0, pos) + 1

# (key in the note, module, start string in the source, stop string)
ITEMS = [
    ('variable {r', 'Upper', 'variable {r : ℕ} (n : Fin r → ℕ)', '\n'),
    ('def X', 'Upper', 'def X (i : Fin r)', '\n\n'),
    ('def W', 'Upper', 'def W (v :', '\n\n'),
    ('def dist1', 'Upper', 'def dist1 (u v', '\n\n'),
    ('def E', 'Upper', 'def E : Finset', '\n\n'),
    ('def cls', 'Upper', 'def cls (i0', '\n\n'),
    ('def S', 'Upper', 'def S : ℕ :=', '\n\n'),
    ('def excess', 'Main', 'def excess : ℤ :=', '\n\n'),
    ('def lengths', 'Main', 'def lengths : Set ℤ :=', '\n\n'),
    ('def loss2', 'Extremal', 'def loss2 (u v', '\n\n'),
    ('theorem exact_formula', 'Main', 'theorem exact_formula', ' := by'),
    ('theorem optimal_iff_even', 'Extremal', 'theorem optimal_iff_even', ' := by'),
    ('theorem optimal_iff_odd', 'Extremal', 'theorem optimal_iff_odd', ' := by'),
    ('theorem optimal_iff_two_odd', 'Extremal', 'theorem optimal_iff_two_odd', ' := by'),
]
starts = []
for key, mod, s0, s1 in ITEMS:
    assert note_text.count(key + ' ') == 1 or key.startswith('variable'), ("key not unique in note", key, note_text.count(key + ' '))
    starts.append((note_text.index(key + ' ') if not key.startswith('variable') else note_text.index(key), key, mod, s0, s1))
order_in_note = [k for _, k, *_ in sorted(starts)]
print("order of the items in the note:", order_in_note)
starts_sorted = sorted(starts)
allsame = True
for idx, (pos, key, mod, s0, s1) in enumerate(starts_sorted):
    end = starts_sorted[idx + 1][0] if idx + 1 < len(starts_sorted) else len(note_text)
    note_item = note_text[pos:end]
    spos, lean_item = grab(src[mod], s0, s1)
    a = toks(note_item)
    b = toks(translit(lean_item))
    l1 = lineno(src[mod], spos); l2 = l1 + lean_item.rstrip('\n').count('\n')
    where = f"{mod}.lean:{l1}" + (f"-{l2}" if l2 != l1 else "")
    # line structure (after transliteration, ignoring runs of blanks)
    norm = lambda s: [toks(x) for x in s.strip('\n').split('\n') if x.strip()]
    same_lines = norm(note_item) == norm(translit(lean_item))
    if a == b:
        print(f"{key:28s} {where:22s} identical token sequences ({len(a):3d} tokens); same line breaks: {same_lines}")
    else:
        allsame = False
        print(f"{key:28s} {where:22s} DIFFERENT ({len(a)} vs {len(b)} tokens)")
        for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, a, b).get_opcodes():
            if tag != 'equal':
                print("     ", tag, '| note:', ' '.join(a[i1:i2]), '| lean:', ' '.join(b[j1:j2]))
print("ALL ITEMS TOKEN-IDENTICAL" if allsame else "SOME ITEM DIFFERS")
# anything in the verbatim blocks that is not one of the items?
covered = sum(len(toks(note_text[p:(starts_sorted[i + 1][0] if i + 1 < len(starts_sorted) else len(note_text))]))
              for i, (p, *_ ) in enumerate(starts_sorted))
print("tokens in the verbatim blocks:", len(toks(note_text)), "; tokens covered by the 14 items:", covered,
      "; text before the first item:", repr(note_text[:starts_sorted[0][0]]))
used = sorted({ch for _, _, mod, s0, s1 in starts for ch in grab(src[mod], s0, s1)[1] if ord(ch) > 127})
print("non-ASCII symbols in the 14 source items:", ' '.join(used))
print("non-ASCII characters in the verbatim blocks of the note:", sorted({ch for ch in note_text if ord(ch) > 127}))
