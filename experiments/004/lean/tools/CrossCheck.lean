import PowerMaps.Main

/-!
Cross-check of the Lean definitions against the Python reference implementation
(`code/family_a.py`, `code/explicit_bijections.py`).  This file is NOT part of the library and no
proof depends on it: it only evaluates the Lean definitions (multiplication of `Q32 v` and of
`Grp v m`, natural powers, `beta`, the maps `betaEquiv` / `evenEquiv`) and writes the values to a
text file, which `tools/crosscheck.py` compares with the values computed by the Python code.

  lake env lean tools/CrossCheck.lean          (writes logs/crosscheck_lean_values.txt)
  python3 -B tools/crosscheck.py               (compares)
-/

open PowerMaps Q32

def showQ {v : Variant} (q : Q32 v) : String :=
  s!"{q.i.val} {q.j1.val} {q.j2.val} {q.e.val}"

def showG {v : Variant} {m : ℕ} (x : Grp v m) : String :=
  s!"{x.x1.val} {x.x2.val} {showQ x.q}"

def allGrp (v : Variant) (m : ℕ) : List (Grp v m) :=
  (List.range m).flatMap fun a => (List.range m).flatMap fun b =>
    (Q32.all v).map fun q => ⟨(a : ZMod m), (b : ZMod m), q⟩

def vname : Variant → String
  | .G => "G"
  | .H => "H"

def linesQ (v : Variant) : List String :=
  (Q32.all v).flatMap fun q => (Q32.all v).map fun r =>
    s!"Q {vname v} | {showQ q} | {showQ r} | {showQ (q * r)}"

def linesQinv (v : Variant) : List String :=
  (Q32.all v).map fun q =>
    s!"I {vname v} | {showQ q} | {showQ q⁻¹} | {if neg₁ q then 1 else 0} {if neg₂ q then 1 else 0}"

def linesMul (v : Variant) (m : ℕ) : List String :=
  (allGrp v m).flatMap fun x => (allGrp v m).map fun y =>
    s!"M {vname v} {m} | {showG x} | {showG y} | {showG (x * y)}"

def linesPow (v : Variant) (m : ℕ) : List String :=
  (List.range (4 * m)).flatMap fun t => (allGrp v m).map fun x =>
    s!"P {vname v} {m} {t} | {showG x} | {showG (x ^ t)}"

def linesBeta : List String :=
  (Q32.all Variant.G).map fun q => s!"B | {showQ q} | {showQ (beta q)}"

/-- The bijection used in `exists_equiv_pow` for the exponent `t`. -/
def Ft (m t : ℕ) (x : G m) : H m :=
  if t % 4 = 2 then evenEquiv m t x else betaEquiv m x

def linesF (m : ℕ) : List String :=
  (List.range (4 * m)).flatMap fun t => (allGrp Variant.G m).map fun x =>
    s!"F {m} {t} | {showG x} | {showG (Ft m t x)}"

#eval show IO Unit from do
  let out := linesQ .G ++ linesQ .H ++ linesQinv .G ++ linesQinv .H
    ++ linesMul .G 3 ++ linesMul .H 3
    ++ linesPow .G 3 ++ linesPow .H 3 ++ linesPow .G 5 ++ linesPow .H 5
    ++ linesBeta ++ linesF 3 ++ linesF 5 ++ linesF 9
  IO.FS.writeFile "logs/crosscheck_lean_values.txt" (String.intercalate "\n" out ++ "\n")
  IO.println s!"wrote {out.length} lines"
