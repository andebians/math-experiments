/-
Machine-checked axiom audit of the package (run by verify.sh with
`lake env lean tools/AxiomAudit.lean`).

This file is not part of the library `CrossDist`.  It uses metaprogramming to inspect the
compiled environment, so the restrictions of `tools/scan_forbidden.py` are not applied to it; it
declares nothing that the library uses.

It enumerates EVERY constant declared in the modules of the package (not a hand-kept list of
names), the automatically generated auxiliary constants included, and it ends with an error
(hence with a non-zero exit status of `lean`) unless all of the following hold.

1. Every module of the lists below is in the environment, and the environment contains no other
   module of the package.
2. No constant of the package is an axiom or an opaque constant.
3. The dependency cone of the constants of the package (all constants that they use, directly
   or indirectly, in their types and values) contains no axiom other than `propext`,
   `Classical.choice`, `Quot.sound`.  In particular it does not contain `sorryAx`, and it
   contains none of the upstream placeholders `*.statement`.
4. The dependency cone of the constants of the unconditional modules contains no constant that
   is declared in a module of the announced statements, in a module of the conditional part, or
   in the package `FormalConjectures`.
-/
import CrossDist
import Lean

open Lean Elab Command

namespace CrossDistAudit

def uncondMods : List Name := [`CrossDist.Basic, `CrossDist.Multiquadratic, `CrossDist.SqDistIndep, `CrossDist.DistanceIdeal, `CrossDist.Moebius, `CrossDist.RealCircles, `CrossDist.MoebiusCount, `CrossDist.AdaptedCount, `CrossDist.AdaptedWitness, `CrossDist.Links, `CrossDist.Counting, `CrossDist.CurveCombinatorics, `CrossDist.SevenAnchors, `CrossDist.CubicLemma, `CrossDist.FourFour, `CrossDist.CircleExample, `CrossDist.CollinearExample, `CrossDist.Roadmap, `CrossDist.Rev10Identities]

def condMods : List Name := [`CrossDist.Instantiate, `CrossDist.DistanceVariety, `CrossDist.Reduction, `CrossDist.Effective, `CrossDist.SpecialSet]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def placeholders : List Name := [`UniformBombieriLang.statement, `BombieriLangHypersurface.statement, `MordellPlaneCurves.statement, `BombieriLangHeights.statement]

def usedBy (ci : ConstantInfo) : List Name :=
  let base := ci.getUsedConstantsAsSet.toList
  match ci with
  | .inductInfo v => base ++ v.all ++ v.ctors
  | .ctorInfo v => v.induct :: base
  | .recInfo v => base ++ v.all
  | _ => base

partial def cone (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then cone env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => cone env rest seen
      | some ci => cone env (usedBy ci ++ rest) seen

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

def isThm : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

def isDef : ConstantInfo → Bool
  | .defnInfo _ => true
  | _ => false

def isAxiom : ConstantInfo → Bool
  | .axiomInfo _ => true
  | _ => false

end CrossDistAudit

open CrossDistAudit in
run_cmd do
  let env ← getEnv
  let mods := uncondMods ++ condMods
  let mut problems : Array String := #[]
  -- 1. the modules
  for m in mods do
    if (env.getModuleIdx? m).isNone then
      problems := problems.push s!"module {m} is not in the environment"
  for m in env.header.moduleNames do
    if (`CrossDist).isPrefixOf m && m != `CrossDist && !mods.contains m then
      problems := problems.push s!"module {m} is in the environment but is not classified"
  -- the constants of the package
  let mut roots : Array (Name × Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let some m := moduleOf env n then
      if mods.contains m then roots := roots.push (m, n, ci)
  IO.println s!"constants declared in the {mods.length} modules of the package: {roots.size}"
  let mut nThmAll : Nat := 0
  let mut nDefAll : Nat := 0
  for m in mods do
    let rs := roots.filter fun r => r.1 == m
    let nThm := (rs.filter fun r => isThm r.2.2).size
    let nDef := (rs.filter fun r => isDef r.2.2).size
    nThmAll := nThmAll + nThm
    nDefAll := nDefAll + nDef
    let part := if uncondMods.contains m then "unconditional" else "conditional"
    IO.println s!"  {m} ({part}): {rs.size} constants, of which {nThm} theorems and {nDef} definitions"
  IO.println s!"in all: {nThmAll} theorems, {nDefAll} definitions, {roots.size - nThmAll - nDefAll} other constants (structures, constructors, recursors)"
  -- 2. kinds
  for (m, n, ci) in roots do
    match ci with
    | .axiomInfo _ => problems := problems.push s!"{n} (module {m}) is an axiom"
    | .opaqueInfo _ => problems := problems.push s!"{n} (module {m}) is an opaque constant"
    | _ => pure ()
  -- 3. axioms in the dependency cone of the whole package
  let cl := cone env (roots.toList.map fun r => r.2.1) {}
  IO.println s!"dependency cone of the package: {cl.size} constants"
  let mut axs : List Name := []
  for n in cl do
    if let some ci := env.find? n then
      if isAxiom ci then axs := n :: axs
  IO.println s!"axioms in the dependency cone of the package: {axs}"
  for a in axs do
    if !allowedAxioms.contains a then
      problems := problems.push s!"the dependency cone of the package contains the axiom {a}"
  for f in ``sorryAx :: placeholders do
    IO.println s!"  cone contains {f}: {cl.contains f}"
    if cl.contains f then
      problems := problems.push s!"the dependency cone of the package contains {f}"
  for f in placeholders do
    if !env.contains f then
      problems := problems.push s!"the upstream placeholder {f} was not found (name changed?)"
  -- 4. the unconditional part
  let ru := roots.filter fun r => uncondMods.contains r.1
  let cu := cone env (ru.toList.map fun r => r.2.1) {}
  let mut byRoot : Std.HashMap Name Nat := {}
  let mut leaks : Array Name := #[]
  for n in cu do
    match moduleOf env n with
    | none => byRoot := byRoot.insert `«no module» (byRoot.getD `«no module» 0 + 1)
    | some m =>
      let r := m.getRoot
      byRoot := byRoot.insert r (byRoot.getD r 0 + 1)
      if r == `Statements || r == `FormalConjectures || condMods.contains m then leaks := leaks.push n
  IO.println s!"dependency cone of the {ru.size} constants of the unconditional modules: {cu.size} constants"
  let parts := byRoot.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  for (r, k) in parts do
    IO.println s!"  declared in modules {r}.*: {k}"
  if leaks.size > 0 then
    problems := problems.push s!"the unconditional part uses constants of the announced statements or of the conditional part: {leaks.toList.take 10}"
  if problems.size > 0 then
    for p in problems do IO.println s!"PROBLEM: {p}"
    throwError "axiom audit: {problems.size} problem(s)"
  IO.println "axiom audit: OK"
