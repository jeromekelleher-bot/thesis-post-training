import Lean
import Thesis

open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[index.toNat]!
    unless `Thesis |>.isPrefixOf moduleName do continue
    match info with
    | .thmInfo _ | .axiomInfo _ =>
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "disallowed axiom {ax} in {name}"
      checked := checked + 1
    | _ => pure ()
  if checked == 0 then throwError "no thesis theorems loaded"
  logInfo m!"Audited {checked} thesis theorem and axiom declarations."
