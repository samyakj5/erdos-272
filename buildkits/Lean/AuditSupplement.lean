module
import Lean272
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

open Lean Elab Command in
elab "#audit_supplement" : command => do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut total : Nat := 0
  for name in env.header.moduleNames, md in env.header.moduleData do
    if name.toString.startsWith "Lean272." ||
        name == `Conjectures.Erdos272.TriplePrice || name == `Conjectures.Erdos272.TripleSupply then
      let mut count : Nat := 0
      for decl in md.constNames do
        let axioms ← collectAxioms decl
        let unexpected := axioms.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{decl} depends on unexpected axioms {unexpected}"
        count := count + 1
      if count == 0 then throwError "No declarations found in {name}"
      modules := modules + 1
      total := total + count
      logInfo m!"{name} passed. Checked {count} declarations."
  unless modules == 51 do throwError "Expected 51 modules, found {modules}"
  logInfo m!"Supplement passed. Checked {total} declarations in {modules} modules."

#audit_supplement
