module

public import Conjectures.Erdos272.ReduceJoint
public import Conjectures.Erdos272.ReduceTableBase
public import Conjectures.Erdos272.FiveThousand

/-! The unrestricted maximum on every board of at least 4,000 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Mid

theorem bound_4000 (hn : 4000 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases h : 5000 ≤ n
  · exact bound_5000 h hf hb
  apply from_table hf hb (by omega) (by omega) tableBase (by decide) (by decide) (by decide)
    hn (by change n ≤ 4999; omega) (by change 34750000 ≤ 9000*n; omega)
  intro t
  have hp := weak_pair (t:=t) (v:=86250) (by omega : n ≤ 5000) (by unfold unit; omega)
  simpa only [fee,policyBase,ite_self] using hp

theorem exact_4000 (hn : 4000 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_4000 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_4000 (hn : 4000 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_4000 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_4000 :
    ∀ n : ℕ, 4000 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_4000 hn).1,?_⟩
  exact fun _ h => (exact_4000 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
