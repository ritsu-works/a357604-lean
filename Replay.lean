import Lean

/-!
Recheck the compiled mathematical declarations in a fresh environment with only
the module's prerequisites. Check the transitive axiom set of the main theorem.
This uses Lean 4's own kernel again, in a new process.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let file := args.headD "A357604.olean"
  let (data, _) ← readModuleData file
  let env ← importModules data.imports {} 0
  let goal := `Upward.A357604_upward
  if env.contains goal then throw <| IO.userError "Target unexpectedly present before replay"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for ci in data.constants do
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration: {ci.name}"
    if let .axiomInfo _ := ci then
      throw <| IO.userError s!"Module added an axiom: {ci.name}"
    decls := decls.insert ci.name ci
  let checked ← env.replay decls
  for (n, _) in decls.toList do
    unless checked.contains n do
      throw <| IO.userError s!"Missing after replay: {n}"
  let some (.thmInfo _) := checked.find? goal
    | throw <| IO.userError "Missing final theorem"
  let (axs, _) ← (collectAxioms goal : CoreM (Array Name)).toIO
    { fileName := file, fileMap := default } { env := checked }
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axs.all (fun n => allowed.contains n) do
    throw <| IO.userError s!"Unexpected axiom among {axs}"
  IO.println s!"PASS: Lean kernel replayed {decls.size} declarations from {file}."
  IO.println s!"PASS: {goal} is a theorem. Axioms: {axs}"
