module

public import Conjectures.Erdos272.GirthHigh
public import Conjectures.Erdos272.GirthMidPrices
public import Conjectures.Erdos272.Cypress450
public import Conjectures.Erdos272.Bay450
public import Conjectures.Erdos272.FiveHundred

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

theorem bound_450 (hn : 450 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 500 ≤ n
  · exact bound_500 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  have hu : n ≤ 499 := by omega
  by_cases hh : 10000*B.card ≤ 800*n
  case neg => exact h.dominant450 hn hu (by omega)
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hmed : B.card ≤ 36
  · by_cases hl : B.card ≤ 2*Y.card ∨ 10 ≤ Y.card ∨
        (6 ≤ Y.card ∧ 23 ≤ B.card) ∨ (9 ≤ Y.card ∧ 21 ≤ B.card)
    · exact r.bay450 h hn hu hk hl hmed h₂
    have hl' : Y.card ≤ 9 ∧ 2*Y.card < B.card := by omega
    by_cases ht : 35 ≤ B.card
    · exact Girth.limited_five h r hn hu ht (by omega) (by omega)
    by_cases hsmall : Y.card ≤ 3
    · exact Girth.little h r hn hu (by omega) h₂ (by omega : B.card ≤ 34)
        (Nat.pow_le_pow_left (show Y.card-1 ≤ 2 by omega) 2)
        (Girth.few_sound Girth.few34 hn (by omega))
    by_cases hfew : B.card ≤ 28 ∧ Y.card ≤ 4
    · exact Girth.little h r hn hu (by omega) h₂ hfew.1
        (Nat.pow_le_pow_left (show Y.card-1 ≤ 3 by omega) 2)
        (Girth.few_sound Girth.few28 hn (by omega))
    by_cases hlow : B.card ≤ 21 ∧ Y.card ≤ 5
    · exact Girth.little h r hn hu (by omega) h₂ hlow.1
        (Nat.pow_le_pow_left (show Y.card-1 ≤ 4 by omega) 2)
        (Girth.few_sound Girth.few21 hn (by omega))
    exact r.cypress450 h hn hu hl'.2 (by omega) (by omega) hl'.1
      (by omega) (by omega) (by omega) (by omega)
  by_cases hy : Y.card ≤ 5
  · exact Girth.limited_five h r hn hu (by omega) (by omega) hy
  exact Girth.bridge450 h r hn hu hk hh (by omega) (by omega)

theorem exact_450 (hn : 450 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_450 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_450 (hn : 450 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_450 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_450 :
    ∀ n : ℕ, 450 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_450 hn).1,?_⟩
  exact fun _ h => (exact_450 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272


