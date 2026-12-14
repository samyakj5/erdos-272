module

public import Conjectures.Erdos272.Mangrove632
public import Conjectures.Erdos272.LimeMiddle
public import Conjectures.Erdos272.Rise632
public import Conjectures.Erdos272.RiseExtra
public import Conjectures.Erdos272.SixNinety

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.CoveCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem bound_632 (hn : 632 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 690 ≤ n
  · exact bound_690 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  have hu : n ≤ 689 := by omega
  have hr := h.regular632 (by omega) (by omega)
  by_cases hh : 25*B.card ≤ 2*n
  case neg => exact h.dominant632 (by omega) (by omega) hr (by omega)
  by_cases hs' : 10000*B.card ≤ 649*n
  case neg => exact h.middle632 (by omega) hu hr (by omega) hh
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hs'' : 635*n < 10000*B.card
  · by_cases hy : 5 ≤ Y.card
    · exact r.fringe632 h hn hu hk hy hs'' hs'
    exact r.little632 h hn hu hr hs' (by omega) (by omega)
  by_cases hl : B.card*5 ≤ Y.card*8
  · exact r.rise632 h hn hu hk hl (by omega) h₂
  by_cases hy : Y.card < 5
  · exact r.little632 h hn hu hr hs' (by omega) hy
  by_cases hy' : Y.card = 5
  · exact r.five632 h hn hu (by omega) (by omega) hy'
  by_cases he : 12 ≤ Y.card ∧ Y.card ≤ 17 ∧ B.card*4 ≤ Y.card*7
  · exact r.rise_extra h hn hu hk he.2.2 (by omega) he.1 he.2.1
  exact r.mangrove632 h hn hu (by omega) (by omega) (by omega) he

theorem exact_632 (hn : 632 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_632 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_632 (hn : 632 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_632 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_632 :
    ∀ n : ℕ, 632 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_632 hn).1,?_⟩
  exact fun _ h => (exact_632 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
