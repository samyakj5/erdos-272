module
import ArchivedSmall
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

open Lean Elab Command in
/-- Fail the build if the named proof depends on an extra assumption. -/
elab "#audit_proof " id:ident : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← collectAxioms decl
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwErrorAt id "{decl} depends on unexpected axioms {unexpected}"
  logInfo m!"{decl} passed the axiom audit. Dependencies: {axioms}"


#audit_proof Conjectures.Erdos272.erdos_272_to_19
#audit_proof Conjectures.Erdos272.erdos_272_twenty
#audit_proof low_board_maximum
