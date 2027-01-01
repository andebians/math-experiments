import DistanceCurves
open Lean

/-! Checks every declaration of this package, not only the theorems of the paper: none is an
axiom, `opaque`, `unsafe` or `partial`, and all axioms used are the three standard ones.
Also prints which definitions of this package the theorems of the paper mention, directly or
through other definitions; these are the definitions a reader has to check. -/

/-- All constants on which the given ones depend. -/
partial def reach (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | n :: t, s =>
    if s.contains n then reach env t s else
    match env.find? n with
    | none => reach env t (s.insert n)
    | some c =>
      let used := c.type.getUsedConstants ++
        (c.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[])
      let used := match c with
        | .inductInfo v => used ++ v.ctors.toArray ++ v.all.toArray
        | .ctorInfo v => used.push v.induct
        | .recInfo v => used ++ v.all.toArray
        | _ => used
      reach env (used.toList ++ t) (s.insert n)

def inPackage (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.getRoot == `DistanceCurves
  | none => false

run_meta do
  let env ← getEnv
  let own := env.constants.map₁.toList.filter fun (n, _) => inPackage env n
  let mut theorems := 0
  for (n, c) in own do
    if c.isUnsafe || c.isPartial then throwError "{n} is unsafe or partial"
    match c with
    | .axiomInfo _ => throwError "{n} is an axiom"
    | .opaqueInfo _ => throwError "{n} is opaque"
    | .thmInfo _ => theorems := theorems + 1
    | _ => pure ()
  let all := reach env (own.map (·.1)) {}
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in all.toList do
    match env.find? n with
    | none => throwError "{n} is missing"
    | some (.axiomInfo _) =>
      unless standard.contains n do throwError "non-standard axiom {n}"
    | _ => pure ()
  IO.println s!"{own.length} constants of the package, {theorems} of them theorems; standard axioms only"
  -- the statements
  let paper := own.filter fun (n, c) => (`DistanceCurves.Paper).isPrefixOf n && c.isTheorem
  let mut stated : NameSet := {}
  for (_, c) in paper do
    stated := reach env c.type.getUsedConstants.toList stated
  let defs := stated.toList.filter fun n => inPackage env n && !n.isInternal &&
    (match env.find? n with
      | some (.defnInfo _) | some (.inductInfo _) => true
      | _ => false)
  let defs ← defs.filterM fun n => return (← findDeclarationRanges? n).isSome
  IO.println s!"definitions used in the statements: {(defs.map toString).mergeSort}"
