module
import Conjectures.Erdos272.ThreeHundred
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

-- The exact cutoff, with the original quantifiers and no auxiliary definitions.
example : ∀ n : ℕ, 300 ≤ n → IsGreatest
    {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
      (∀ i, A i ⊆ Finset.Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
        A i ∩ A j = (Finset.range k).image (fun u => a + u*d)}
    (n.choose 2 + (n+3)/4) := Conjectures.Erdos272.erdos_272_300

#audit_proof Conjectures.Erdos272.erdos_272_300
#audit_proof Conjectures.Erdos272.bound_300
