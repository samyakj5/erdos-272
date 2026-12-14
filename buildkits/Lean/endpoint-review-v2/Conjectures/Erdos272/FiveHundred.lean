module

public import Conjectures.Erdos272.GroveMidPrices
public import Conjectures.Erdos272.Spruce500
public import Conjectures.Erdos272.Fir500
public import Conjectures.Erdos272.Pond500
public import Conjectures.Erdos272.FiveSeventyFive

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

theorem bound_500 (hn : 500 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 575 ≤ n
  · exact bound_575 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  have hu : n ≤ 574 := by omega
  by_cases hh : 10000*B.card ≤ 790*n
  case neg => exact h.dominant500 hn hu (by omega)
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hmed : B.card ≤ 37
  · by_cases hl : Y.card ≤ 9 → B.card ≤ 2*Y.card
    · exact r.pond500 h hn hu hk hl hmed h₂
    have hl' : Y.card ≤ 9 ∧ 2*Y.card < B.card := by omega
    by_cases hk7 : 7 ≤ Y.card
    · exact r.fir500 h hn hu (by omega) hmed hk7 (by omega)
    by_cases hy : Y.card = 2
    · exact Grove.little h r hn hu (by omega) h₂ (by omega : B.card ≤ 790*n/10000)
        (by rw [hy];decide : (Y.card-1)^2 ≤ 1) (Grove.tiny_two hn hu)
    by_cases hsmall : B.card ≤ 33 ∧ Y.card ≤ 4
    · exact Grove.little h r hn hu (by omega) h₂ hsmall.1
        (Nat.pow_le_pow_left (show Y.card-1 ≤ 3 by omega) 2)
        (Grove.few_sound Grove.few33 hn (by omega))
    by_cases hlow : B.card ≤ 25 ∧ Y.card ≤ 5
    · exact Grove.little h r hn hu (by omega) h₂ hlow.1
        (Nat.pow_le_pow_left (show Y.card-1 ≤ 4 by omega) 2)
        (Grove.few_sound Grove.few25 hn (by omega))
    exact r.spruce500 h hn hu (by omega) hh (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  by_cases hy : Y.card = 2
  · exact Grove.little h r hn hu (by omega) h₂ (by omega : B.card ≤ 790*n/10000)
      (by rw [hy];decide : (Y.card-1)^2 ≤ 1) (Grove.tiny_two hn hu)
  by_cases hl : (B.card = 38 → 12 ≤ Y.card) ∧ (B.card = 39 → 6 ≤ Y.card) ∧ 5 ≤ Y.card
  · exact Grove.bridge500 h r hn hu hk hh (by omega) hl.1 hl.2.1 hl.2.2
  exact r.spruce500 h hn hu (by omega) hh (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

theorem exact_500 (hn : 500 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_500 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_500 (hn : 500 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_500 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_500 :
    ∀ n : ℕ, 500 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_500 hn).1,?_⟩
  exact fun _ h => (exact_500 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272


