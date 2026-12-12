/-
Kernel replay of the whole dependency cone of the package, starting from an empty environment
(run by verify.sh with `lake env lean tools/ConeReplay.lean`).

This file is not part of the library `CrossDist`; see the remark in `tools/AxiomAudit.lean`.

`leanchecker CrossDist.X` replays the declarations of the module `CrossDist.X` on top of the
`.olean` files of the modules it imports, which it trusts.  Mathlib and the other dependencies
are not compiled by `verify.sh`: their `.olean` files are downloaded (`lake exe cache get`).
Here every constant that a constant of the package depends on, directly or indirectly (Mathlib,
Batteries, the Lean core library and the definitions of the announced statement files
included), is sent to the kernel again, in an environment that starts empty.  The command ends
with an error unless the replay succeeds, the replayed environment contains no axiom other
than `propext`, `Classical.choice`, `Quot.sound`, and every constant of the package is present
in the replayed environment with the type and the value that it has in the compiled package.

What this does not cover: the correctness of the kernel itself, and whether the statements say
what they are meant to say.
-/
import CrossDist
import Lean.Replay

open Lean Elab Command

namespace CrossDistReplay

def mods : List Name := [`CrossDist.Basic, `CrossDist.Multiquadratic, `CrossDist.SqDistIndep, `CrossDist.DistanceIdeal, `CrossDist.Moebius, `CrossDist.RealCircles, `CrossDist.MoebiusCount, `CrossDist.AdaptedCount, `CrossDist.AdaptedWitness, `CrossDist.Links, `CrossDist.Counting, `CrossDist.CurveCombinatorics, `CrossDist.SevenAnchors, `CrossDist.CubicLemma, `CrossDist.FourFour, `CrossDist.CircleExample, `CrossDist.CollinearExample, `CrossDist.Roadmap, `CrossDist.Rev10Identities,
  `CrossDist.Instantiate, `CrossDist.DistanceVariety, `CrossDist.Reduction, `CrossDist.Effective, `CrossDist.SpecialSet]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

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

end CrossDistReplay

open CrossDistReplay in
run_cmd do
  let env ← getEnv
  let mut roots : List Name := []
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if mods.contains env.header.moduleNames[idx.toNat]! then
        roots := n :: roots
  IO.println s!"constants declared in the modules of the package: {roots.length}"
  let cl := cone env roots ({} : NameSet)
  IO.println s!"size of their dependency cone: {cl.size}"
  let mut byMod : Std.HashMap Nat (Array (Name × ConstantInfo)) := {}
  let mut byRoot : Std.HashMap Name Nat := {}
  let mut missing : Nat := 0
  let mut noMod : Nat := 0
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  let mut nAx : Nat := 0
  let mut nInd : Nat := 0
  let mut nCtor : Nat := 0
  let mut nRec : Nat := 0
  let mut nOpq : Nat := 0
  let mut nQuot : Nat := 0
  let mut nSkipped : Nat := 0
  let mut nThmNoValue : Nat := 0
  for n in cl do
    match env.find? n with
    | none => missing := missing + 1
    | some ci =>
      if ci.isUnsafe || ci.isPartial then nSkipped := nSkipped + 1
      match ci with
      | .thmInfo _ => nThm := nThm + 1
      | .defnInfo _ => nDef := nDef + 1
      | .axiomInfo _ => nAx := nAx + 1
      | .inductInfo _ => nInd := nInd + 1
      | .ctorInfo _ => nCtor := nCtor + 1
      | .recInfo _ => nRec := nRec + 1
      | .opaqueInfo _ => nOpq := nOpq + 1
      | .quotInfo _ => nQuot := nQuot + 1
      if ci matches .thmInfo _ then
        if (ci.value? (allowOpaque := true)).isNone then nThmNoValue := nThmNoValue + 1
      match env.getModuleIdxFor? n with
      | none => noMod := noMod + 1
      | some idx =>
        byMod := byMod.insert idx.toNat ((byMod.getD idx.toNat #[]).push (n, ci))
        let r := env.header.moduleNames[idx.toNat]!.getRoot
        byRoot := byRoot.insert r (byRoot.getD r 0 + 1)
  IO.println s!"theorems {nThm}, definitions {nDef}, axioms {nAx}, inductive types {nInd}, constructors {nCtor}, recursors {nRec}, opaque constants {nOpq}, quotient primitives {nQuot}"
  IO.println s!"names without declaration: {missing}; without module: {noMod}; unsafe or partial: {nSkipped}; theorems without a proof term: {nThmNoValue}"
  let parts := byRoot.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  for (r, k) in parts do
    IO.println s!"  declared in modules {r}.*: {k}"
  let idxs := (byMod.toList.map (fun p => p.1)).toArray.qsort (fun a b => a < b)
  IO.println s!"modules contributing to the cone: {idxs.size} of {env.header.moduleNames.size}"
  let mut cur ← mkEmptyEnvironment
  let mut chunk : Std.HashMap Name ConstantInfo := {}
  let mut done : Nat := 0
  let t0 ← IO.monoMsNow
  for i in idxs do
    for (n, ci) in byMod.getD i #[] do
      chunk := chunk.insert n ci
    if chunk.size ≥ 3000 then
      cur ← cur.replay chunk
      done := done + chunk.size
      chunk := {}
      let t ← IO.monoMsNow
      IO.eprintln s!"replayed {done} constants (through module {env.header.moduleNames[i]!}), {(t - t0) / 1000} s"
  if chunk.size > 0 then
    cur ← cur.replay chunk
    done := done + chunk.size
  let t1 ← IO.monoMsNow
  IO.println s!"replay complete: {done} constants accepted by the kernel, starting from an empty environment ({(t1 - t0) / 1000} s)"
  let kenv := cur.toKernelEnv
  let axs := cur.constants.fold (init := ([] : List Name)) fun acc n ci =>
    match ci with
    | .axiomInfo _ => n :: acc
    | _ => acc
  IO.println s!"axioms in the replayed environment: {axs}"
  let mut okRoots : Nat := 0
  let mut badRoots : List Name := []
  for n in roots do
    match env.find? n, kenv.find? n with
    | some ci, some ci' =>
      if ci.type == ci'.type && ci.value? (allowOpaque := true) == ci'.value? (allowOpaque := true)
      then okRoots := okRoots + 1 else badRoots := n :: badRoots
    | _, _ => badRoots := n :: badRoots
  IO.println s!"constants of the package present in the replayed environment with the same type and value: {okRoots} of {roots.length}"
  if missing > 0 || nSkipped > 0 || nThmNoValue > 0 then
    throwError "cone replay: {missing} names without declaration, {nSkipped} unsafe or partial constants, {nThmNoValue} theorems without a proof term"
  if !(axs.all fun a => allowedAxioms.contains a) then
    throwError "cone replay: unexpected axioms {axs}"
  if !badRoots.isEmpty then
    throwError "cone replay: constants of the package missing or different after the replay: {badRoots.take 10}"
  IO.println "cone replay: OK"
