import DistanceFields
import Lean

/-! Collects the axioms behind every theorem of the package, not only those named in
`DistanceFields/Audit.lean`, and fails if one of them is not a standard axiom or if the package
declares an axiom, an opaque constant or an unsafe or partial definition.  All constants reachable
from the package, including those of Mathlib, are visited once.
Run with `lake env lean tools/AllAxioms.lean`. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let std := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut constants : Nat := 0
  let mut theorems : Nat := 0
  let mut bad : Array Name := #[]
  let mut stack : Array Name := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`DistanceFields).isPrefixOf m then
      for c in data.constNames do
        let some i := env.find? c | throwError "unknown constant {c}"
        constants := constants + 1
        stack := stack.push c
        if i.isUnsafe || i.isPartial then bad := bad.push c
        match i with
        | .axiomInfo _ | .opaqueInfo _ => bad := bad.push c
        | .thmInfo _ => theorems := theorems + 1
        | _ => pure ()
  let mut seen : Std.HashSet Name := {}
  let mut used : Array Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | throwError "unknown constant {c}"
    if i matches .axiomInfo _ then used := used.push c
    let next := i.type.getUsedConstants ++
      ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    stack := stack ++ next
    if let .inductInfo v := i then stack := stack ++ v.ctors.toArray
  bad := bad ++ used.filter fun a => !std.contains a
  if theorems == 0 || !bad.isEmpty then
    throwError "axiom check failed: {theorems} theorems, offending names {bad}"
  logInfo m!"{constants} constants, {theorems} theorems, {seen.size} constants visited; axioms used: {used}"
