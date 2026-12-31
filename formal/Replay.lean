import Lean
import Lean.Replay

/-! Load only the named proof scope. Report transitive axioms. Recheck its
local declarations in an environment with library dependencies alone. -/
open Lean

private def listText (names : List String) : String :=
  String.intercalate "," ((names.eraseDups).mergeSort (· < ·))

private def moduleName (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | none => "<unknown>"
  | some i => env.header.moduleNames[i.toNat]!.toString

private def inspectOne (env : Environment) (n : Name) :
    IO CollectAxioms.State := do
  let some ci := env.find? n | throw <| IO.userError s!"Unknown theorem {n}"
  unless ci.isTheorem do throw <| IO.userError s!"Expected theorem {n}"
  let (_,st) := ((CollectAxioms.collect n).run env).run {}
  let allowed := [`propext,`Classical.choice,`Quot.sound]
  for a in st.axioms do
    if !allowed.contains a then
      throw <| IO.userError s!"Unexpected axiom {a} in {n}"
  let mut modules : Std.HashSet String := {}
  for m in st.visited do
    let mod := moduleName env m
    if mod.startsWith "Arithmetica" then modules := modules.insert mod
  IO.println s!"root\t{n}\t{moduleName env n}\t{listText (st.axioms.toList.map toString)}\t{listText modules.toList}"
  return st

private partial def collectFresh (env base : Environment) (name : Name)
    (acc : Std.HashMap Name ConstantInfo) : IO (Std.HashMap Name ConstantInfo) := do
  if acc.contains name || base.contains name then return acc
  let some ci := env.find? name | throw <| IO.userError s!"Missing {name}"
  if ci.isUnsafe || ci.isPartial || ci.isAxiom then
    throw <| IO.userError s!"Cannot replay {name}"
  let mut result := acc.insert name ci
  for dep in ci.getUsedConstantsAsSet do
    result ← collectFresh env base dep result
  if let .inductInfo i := ci then
    for other in i.all do
      result ← collectFresh env base other result
  return result

def main (args : List String) : IO Unit := do
  let some path := args.head? | throw <| IO.userError "Pass a file of theorem names."
  unless args.length == 1 do throw <| IO.userError "Expected exactly one theorem file."
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Arithmetica}] {}
  let raw ← IO.FS.lines path
  let names := (raw.toList.map String.trim).filter (fun s => !s.isEmpty)
  if names.isEmpty || names.eraseDups.length != names.length then
    throw <| IO.userError "Empty or duplicate theorem list"
  for s in names do
    discard <| inspectOne env s.toName
  let base ← importModules #[
    { module := `Mathlib.Algebra.Order.BigOperators.Ring.Finset },
    { module := `Mathlib.Analysis.Calculus.Deriv.Inv },
    { module := `Mathlib.Analysis.Calculus.Deriv.MeanValue },
    { module := `Mathlib.Analysis.SpecialFunctions.Log.Deriv },
    { module := `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds },
    { module := `Mathlib.Data.Complex.BigOperators },
    { module := `Mathlib.Tactic.FieldSimp },
    { module := `Mathlib.Tactic.Linarith },
    { module := `Mathlib.Tactic.LinearCombination },
    { module := `Mathlib.Tactic.Positivity }] {}
  let mut needed : Std.HashMap Name ConstantInfo := {}
  for s in names do
    needed ← collectFresh env base s.toName needed
  IO.eprintln s!"Replaying {needed.size} declarations with the listed mathlib imports as the base"
  -- Auxiliary names such as _proof_1 can recur across source modules.
  -- Feed the normal Lean replayer one module at a time in import order.
  -- Each next pass keeps the freshly checked kernel environment and
  -- starts a new elaborator name index. No source declarations are copied.
  let mut checked := base
  let mut count := 0
  for mod in env.header.moduleNames.filter (fun m => m.toString.startsWith "Arithmetica.") do
    let mut group : Std.HashMap Name ConstantInfo := {}
    for (name,ci) in needed.toList do
      if moduleName env name == mod.toString then group := group.insert name ci
    if !group.isEmpty then
      IO.eprintln s!"Verifying {mod} ({group.size})"
      let fresh ← checked.replay group
      checked := Environment.ofKernelEnv fresh.toKernelEnv
      count := count + group.size
  if count != needed.size then throw <| IO.userError "Unowned declarations"
  -- The elaborator's contains uses its local name index. Look up the
  -- exact names in the accumulated kernel environment, including bodies.
  for (name, original) in needed do
    let some ci := checked.toKernelEnv.find? name |
      throw <| IO.userError s!"No replayed declaration {name}"
    unless ci.type == original.type && ci.levelParams == original.levelParams &&
        ci.value? true == original.value? true do
      throw <| IO.userError s!"Replayed declaration differs: {name}"
  IO.println s!"replayed\t{names.length}\t{needed.size}"
