module

public import Conjectures.Erdos272.FourThousand
public import Conjectures.Erdos272.ReduceTableLow
public import Conjectures.Erdos272.ReduceTableMid
public import Conjectures.Erdos272.ReduceClipped

/-! The unrestricted maximum for every board with at least 3,000 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Mid

theorem improved_pair (hn : 2200 ≤ n) (hM : n ≤ 5000) {v : ℕ} (he : 345*unit ≤ v*n) :
    PairCharge n t (unit+t*(if t ≤ 8 then 35000 else v)) := by
  split
  next ht =>
    intro G x y hf hb hx hy hne
    have h := PairRay.clipped2200 hn hM ht hf hb hx hy hne
    unfold unit
    nlinarith only [h]
  exact weak_pair hM he

theorem bound_3000 (hn : 3000 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases h : 4000 ≤ n
  · exact bound_4000 h hf hb
  by_cases ht : 3200 ≤ n
  · apply from_table hf hb hn (by omega) tableMid (by decide) (by decide) (by decide)
      ht (by change n ≤ 3999; omega) (by change 34750000 ≤ 10860*n; omega)
    intro t
    exact improved_pair (v:=108000) (by omega) (by omega) (by unfold unit; omega)
  apply from_table hf hb hn (by omega) tableLow (by decide) (by decide) (by decide)
    hn (by change n ≤ 3199; omega) (by change 34750000 ≤ 11584*n; omega)
  intro t
  exact improved_pair (v:=115000) (by omega) (by omega) (by unfold unit; omega)

theorem exact_3000 (hn : 3000 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_3000 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_3000 (hn : 3000 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_3000 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_3000 :
    ∀ n : ℕ, 3000 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_3000 hn).1,?_⟩
  exact fun _ h => (exact_3000 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
