import GridHP.Extremal

/-!
Audit scratch file 1: the elaborated statements and an environment scan.
(Not part of the development; nothing here is imported by anything.)
-/

open Lean Elab Command Meta

/-! ## 1. Fully elaborated statements (all binders explicit) -/

#check @GridHP.exact_formula
#check @GridHP.exists_path_of_length
#check @GridHP.length_le
#check @GridHP.optimal_iff_even
#check @GridHP.optimal_iff_odd
#check @GridHP.optimal_iff_two_odd
#check @GridHP.loss2_nonneg
#check @GridHP.loss2_eq_zero_iff
#check @GridHP.loss2_eq_two_iff
#check @GridHP.cls_eq_iff
#check @GridHP.W_eq_card_iff
#check @GridHP.Extremal.key_identity
#check @GridHP.sum_W
#check @GridHP.length_le_of_even
#check @GridHP.length_le_of_odd
#check @GridHP.length_le_two_odd
#check @GridHP.LM.exists_path
#check @GridHP.Main.card_eq_prod
#check @GridHP.box234

/-! ## 2. The definitions as stored in the environment -/

#print GridHP.X
#print GridHP.W
#print GridHP.dist1
#print GridHP.E
#print GridHP.cls
#print GridHP.S
#print GridHP.excess
#print GridHP.lengths
#print GridHP.loss2
#print GridHP.LM.cost

-- the Mathlib notions used in the statements
#print IsGreatest
#print upperBounds
#print Function.Bijective
#print Function.Injective
#print Function.Surjective
#print Even
#print Odd
#print Fin.castSucc
#print Fin.succ
#print Fin.last

/-! ## 3. The same with all elaboration details -/

section
set_option pp.explicit true
set_option pp.coercions true
set_option pp.numericTypes true
set_option pp.funBinderTypes true
#print GridHP.S
#print GridHP.excess
#print GridHP.lengths
#print GridHP.dist1
#print GridHP.X
#print GridHP.W
#print GridHP.E
#print GridHP.cls
#print GridHP.loss2
#check @GridHP.exact_formula
#check @GridHP.optimal_iff_even
end

/-! ## 4. Environment scan -/

def isGridMod (n : Name) : Bool := (`GridHP).isPrefixOf n

/-- kind of a constant -/
def kindOf (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo d =>
    match d.safety with
    | .unsafe => "UNSAFE def"
    | .partial => "PARTIAL def"
    | .safe => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "OPAQUE"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

/-- all constants declared in the modules `GridHP.*` -/
def gridConsts (env : Environment) : Array (Name × Name × ConstantInfo) := Id.run do
  let mods := env.header.moduleNames
  let mut out := #[]
  for (name, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := mods[idx.toNat]!
      if isGridMod mod then
        out := out.push (mod, name, ci)
  return out

run_cmd do
  let env ← getEnv
  let cs := gridConsts env
  let mut counts : Std.HashMap String Nat := {}
  let mut perMod : Std.HashMap Name Nat := {}
  let mut bad : Array String := #[]
  let mut outside : Array Name := #[]
  let mut userNames : Array String := #[]
  for (mod, name, ci) in cs do
    let kind := kindOf ci
    counts := counts.insert kind (counts.getD kind 0 + 1)
    perMod := perMod.insert mod (perMod.getD mod 0 + 1)
    if kind == "axiom" || kind == "UNSAFE def" || kind == "PARTIAL def" || kind == "OPAQUE" then
      bad := bad.push s!"{kind} {name} in {mod}"
    unless (`GridHP).isPrefixOf name do
      outside := outside.push name
    if (`GridHP).isPrefixOf name && !name.isInternalDetail then
      userNames := userNames.push s!"{kind} {name}"
  logInfo m!"modules: {(env.header.moduleNames.filter isGridMod).toList}"
  logInfo m!"number of constants declared in GridHP.* modules: {cs.size}"
  logInfo m!"by kind: {counts.toList}"
  logInfo m!"by module: {perMod.toList}"
  logInfo m!"axioms / unsafe / partial / opaque constants: {bad}"
  logInfo m!"constants whose name is not below the namespace GridHP: {outside.toList}"
  logInfo m!"user-facing names ({userNames.size}):\n{String.intercalate "\n" (userNames.qsort (· < ·)).toList}"

/-! ## 5. Axioms: one traversal for the whole development -/

structure TravState where
  visited : NameSet := {}
  axioms : NameSet := {}
  sorry_ : Bool := false

partial def trav (env : Environment) (c : Name) : StateM TravState Unit := do
  let s ← get
  if s.visited.contains c then return
  modify fun s => { s with visited := s.visited.insert c }
  let collectExpr (e : Expr) : StateM TravState Unit := e.getUsedConstants.forM (trav env)
  match env.find? c with
  | some (.axiomInfo v) =>
    modify fun s => { s with axioms := s.axioms.insert c }
    collectExpr v.type
  | some (.defnInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.thmInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.opaqueInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => collectExpr v.type
  | some (.recInfo v) => collectExpr v.type
  | some (.inductInfo v) => collectExpr v.type *> v.ctors.forM (trav env)
  | none => pure ()

run_cmd do
  let env ← getEnv
  let cs := gridConsts env
  -- (a) union of the axioms used by any constant of the development
  let stAll : TravState := ((cs.forM fun x => trav env x.2.1).run {}).2
  logInfo m!"axioms used anywhere in GridHP.* (union over all {cs.size} constants): {stAll.axioms.toList}"
  logInfo m!"constants visited: {stAll.visited.size}"
  -- (b) the cones of the four cited theorems
  let four := [`GridHP.exact_formula, `GridHP.optimal_iff_even, `GridHP.optimal_iff_odd,
      `GridHP.optimal_iff_two_odd]
  for thm in four do
    let st : TravState := ((trav env thm).run {}).2
    let grid := st.visited.toList.filter fun n =>
      (`GridHP).isPrefixOf n && !n.isInternalDetail
    logInfo m!"{thm}: axioms {st.axioms.toList}; uses {grid.length} named GridHP constants"
  -- (c) which named GridHP constants are not used by any of the four theorems
  let st4 : TravState := ((four.forM (trav env)).run {}).2
  let unused := cs.filterMap fun x =>
    let name := x.2.1
    if (`GridHP).isPrefixOf name && !name.isInternalDetail && !st4.visited.contains name
    then some name else none
  logInfo m!"named GridHP constants outside the cone of the four theorems ({unused.size}): {(unused.qsort (·.toString < ·.toString)).toList}"
  -- (d) does the cone of the four theorems contain Lean.ofReduceBool / Lean.trustCompiler / sorryAx?
  for a in [`Lean.ofReduceBool, `Lean.trustCompiler, `sorryAx, `Lean.reduceBool, `Lean.reduceNat] do
    logInfo m!"cone of the four theorems contains {a}: {st4.visited.contains a};  whole development: {stAll.visited.contains a}"
  -- (e) constants in the cone that are not safe definitions/theorems
  let mut odd : Array String := #[]
  for c in stAll.visited.toList do
    match env.find? c with
    | some ci =>
      let k := kindOf ci
      if k == "UNSAFE def" || k == "PARTIAL def" || k == "OPAQUE" || k == "axiom" then
        odd := odd.push s!"{k} {c}"
    | none => odd := odd.push s!"MISSING {c}"
  logInfo m!"non-standard constants reachable from the development (axioms, opaque, partial, unsafe): {(odd.qsort (· < ·)).toList}"
  logInfo m!"cone of the four theorems: {st4.visited.size} constants, of which GridHP: {(st4.visited.toList.filter fun n => (`GridHP).isPrefixOf n).length}"
  -- (f) the same restricted to the cone of the four theorems
  let mut odd4 : Array String := #[]
  for c in st4.visited.toList do
    match env.find? c with
    | some ci =>
      let k := kindOf ci
      if k == "UNSAFE def" || k == "PARTIAL def" || k == "OPAQUE" || k == "axiom" then
        odd4 := odd4.push s!"{k} {c}"
    | none => odd4 := odd4.push s!"MISSING {c}"
  logInfo m!"non-standard constants in the cone of the four theorems: {(odd4.qsort (· < ·)).toList}"
  -- (g) theorems of the development whose statement is not a proposition, or definitions of type Prop with sorry
  let thms := cs.filter fun x => match x.2.2 with | .thmInfo _ => true | _ => false
  logInfo m!"theorems in the development (incl. auto-generated): {thms.size}"

/-! ## 6. Attributes that change compilation or elaboration -/

run_cmd do
  let env ← getEnv
  let cs := gridConsts env
  let mut impl : Array Name := #[]
  let mut ext : Array Name := #[]
  let mut inst : Array Name := #[]
  let mut red : Array String := #[]
  for (_, name, _) in cs do
    if (Lean.Compiler.getImplementedBy? env name).isSome then impl := impl.push name
    if Lean.isExtern env name then ext := ext.push name
    if Lean.Meta.isInstanceCore env name then inst := inst.push name
    match Lean.getReducibilityStatusCore env name with
    | .reducible => unless name.isInternalDetail do red := red.push s!"{name} (reducible)"
    | .irreducible => red := red.push s!"{name} (irreducible)"
    | _ => pure ()
  logInfo m!"implemented_by: {impl}; extern: {ext}; instances: {inst}"
  logInfo m!"non-default reducibility among named constants: {red}"

/-! ## 7. Where do the two core `opaque` constants come from? (shortest dependency chains) -/

def directDeps (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | _ => #[]

run_cmd do
  let env ← getEnv
  for target in [`Lean.opaqueId, `String.Internal.append] do
    -- breadth-first search from exact_formula
    let mut parent : Std.HashMap Name Name := {}
    let mut queue : Array Name := #[`GridHP.exact_formula]
    let mut seen : NameSet := NameSet.empty.insert `GridHP.exact_formula
    let mut i := 0
    let mut found := false
    while i < queue.size && !found do
      let c := queue[i]!
      i := i + 1
      for d in directDeps env c do
        unless seen.contains d do
          seen := seen.insert d
          parent := parent.insert d c
          queue := queue.push d
          if d == target then found := true
    if found then
      let mut chain : List Name := [target]
      let mut cur := target
      while parent.contains cur do
        cur := parent[cur]!
        chain := cur :: chain
      logInfo m!"chain to {target}: {chain}"
    else
      logInfo m!"{target} not reachable from GridHP.exact_formula"
