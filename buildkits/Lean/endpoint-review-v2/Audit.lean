module
import OuterBridge
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

open Lean Elab Command in
elab "#audit_endpoint " id:ident : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← collectAxioms decl
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwErrorAt id "{decl} depends on unexpected axioms {unexpected}"
  logInfo m!"{decl} passed the axiom audit. Dependencies: {axioms}"

example : ∀ n : ℕ, 1 ≤ n → (n ≤ 20 ∨ 300 ≤ n) → IsGreatest
    {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
      (∀ i, A i ⊆ Finset.Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
        A i ∩ A j = (Finset.range k).image (fun u => a + u*d)}
    (n.choose 2 + (n+3)/4) := Conjectures.Erdos272.erdos_272_outer_20_300

example : ∀ n : ℕ, 1 ≤ n → (n ≤ 20 ∨ 300 ≤ n) →
    Erdos272.maxArithInterCard n = n.choose 2 + (n+3)/4 :=
  Erdos272.outer_value_20_300

example : (∀ N ≥ 1, Erdos272.maxArithInterCard N = N.choose 2 + (N+3)/4) ↔
    ∀ n : ℕ, 21 ≤ n → n ≤ 299 → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Finset.Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (Finset.range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) :=
  Erdos272.remaining_21_299

example : (∀ N ≥ 1, Erdos272.maxArithInterCard N = N.choose 2 + (N+3)/4) ↔
    ∀ N : ℕ, 21 ≤ N → N ≤ 299 → Erdos272.maxArithInterCard N = N.choose 2 + (N+3)/4 :=
  Erdos272.remaining_values_21_299

open Filter Asymptotics in
example :
    (fun N ↦ (Erdos272.maxArithInterCard N - N ^ 2 / 2 : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) :=
  Erdos272.erdos_272.variants.szabo_strong

#audit_endpoint Conjectures.Erdos272.erdos_272_to_19
#audit_endpoint Conjectures.Erdos272.erdos_272_twenty
#audit_endpoint Conjectures.Erdos272.erdos_272_300
#audit_endpoint Conjectures.Erdos272.erdos_272_outer_20_300
#audit_endpoint Erdos272.erdos_272.answer
#audit_endpoint Erdos272.ap_equiv
#audit_endpoint Erdos272.sizes_eq
#audit_endpoint Erdos272.maximum_attained
#audit_endpoint Erdos272.statement_equiv
#audit_endpoint Erdos272.full_statement_equiv
#audit_endpoint Erdos272.missing_range_iff
#audit_endpoint Erdos272.eventual_formula
#audit_endpoint Erdos272.erdos_272.variants.szabo_strong
#audit_endpoint Erdos272.outer_value_20_300
#audit_endpoint Erdos272.remaining_21_299
#audit_endpoint Erdos272.remaining_values_21_299
