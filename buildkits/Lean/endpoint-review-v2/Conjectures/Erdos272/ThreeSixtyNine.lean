module

public import Conjectures.Erdos272.WillowHigh
public import Conjectures.Erdos272.Maple369
public import Conjectures.Erdos272.Tidal369
public import Conjectures.Erdos272.FourHundred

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

theorem bound_369 (hn : 369 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 400 ≤ n
  · exact bound_400 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  have hu : n ≤ 399 := by omega
  by_cases hh : 10000*B.card ≤ 1100*n
  case neg => exact h.dominant369 hn hu (by omega)
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hlow : Y.card ≤ 5 ∧ 2*Y.card < B.card
  · by_cases ht : 15 ≤ B.card
    · exact Willow.limited_low h r hn hu ht (by omega) hlow.1
    exact Willow.little h r hn hu (by omega) h₂ (by omega : B.card ≤ 14)
      (Nat.pow_le_pow_left (show Y.card-1 ≤ 4 by omega) 2)
      (Willow.few_sound Willow.few14 hn (by omega))
  by_cases hl : B.card ≤ 2*Y.card ∨ 8 ≤ Y.card ∨ (6 ≤ Y.card ∧ 21 ≤ B.card)
  · exact r.tidal369 h hn hu hk hl (by omega) h₂ (fun _ => hh)
  exact r.maple369 h hn hu (by omega) (by omega) (by omega) (by omega)

theorem exact_369 (hn : 369 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_369 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_369 (hn : 369 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_369 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_369 :
    ∀ n : ℕ, 369 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_369 hn).1,?_⟩
  exact fun _ h => (exact_369 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272


