module

public import Conjectures.Erdos272.ReduceFinal
public import Conjectures.Erdos272.ReduceTableHigh
public import Conjectures.Erdos272.ReduceTableBroad
public import Conjectures.Erdos272.ReduceTableSmall

/-! The unrestricted maximum on all boards of size at least 2,200. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Finer

theorem bound_2200 (hn : 2200 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 3000 ≤ n
  · exact bound_3000 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  by_cases hh : 25*B.card ≤ 2*n
  case neg => exact h.dominant (by omega) (by omega)
  by_cases hs' : 25*B.card ≤ n
  case neg => exact h.middle (by omega) (by omega) hh
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hl : B.card ≤ 2*Y.card
  case neg => exact r.separate h hn (by omega) hs' (by omega)
  by_cases hy : Y.card ≤ 23
  · exact r.tight h hn (by omega) hk hl (tableSmall Y.card h₂ hy)
      (by decide) (by decide) hn (by change n ≤ 2999; omega)
      (by decide) (by decide) (by decide) (.inl (by decide))
  by_cases hu : n ≤ 2399
  · exact r.tight h hn (by omega) hk hl (tableHigh Y.card (by omega) (by omega))
      (by decide) (by decide) hn hu (by decide) (by decide) (by decide)
      (.inr ⟨by omega,.inl ⟨by decide,hu⟩⟩)
  exact r.tight h hn (by omega) hk hl (tableBroad Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 2400 ≤ n; omega) (by change n ≤ 2999; omega)
      (by decide) (by decide) (by decide) (.inr ⟨by omega,.inr (by decide)⟩)

theorem exact_2200 (hn : 2200 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_2200 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_2200 (hn : 2200 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_2200 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_2200 :
    ∀ n : ℕ, 2200 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_2200 hn).1,?_⟩
  exact fun _ h => (exact_2200 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
