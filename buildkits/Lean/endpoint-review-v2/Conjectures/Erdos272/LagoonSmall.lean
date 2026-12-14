module

public import Conjectures.Erdos272.LagoonFees
public import Conjectures.Erdos272.DockSmall

/-! Small witnesses at clipping one. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace WorstPoint
open scoped Classical
open ShortBound PairRay.DescentArm
variable {F : Family} {n : ℕ} {Y B : Block} {c u : ℤ}

theorem Second.lagoon_count (h : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card) (hj : 2*Y.card ≤ n) :
    (crooked F).card ≤ ((Y.card-1)^2+B.card)*n := by
  have hp : crooked F ⊆ F := filter_subset ..
  have h₀ := twins_plain (PairRay.Descent.tiny_charge (le_refl 1)) h r hp hk hw hj
  have he : (crooked F).card ≤ massSum (crooked F) 1 := by
    have ht := sum_le_sum (s:=crooked F) (fun S hS =>
      show 1 ≤ clipped 1 S from le_min le_rfl (card_pos.mpr
        (fringe_ne (h.good.ne h.many (hp hS)) (mem_crooked.mp hS).2)))
    simpa only [massSum,sum_const,smul_eq_mul,mul_one] using ht
  unfold twinSlots unit at h₀
  rw [mul_left_comm _ 1000000, mul_comm 1000000] at h₀
  omega

private def good (k a b N : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => let n := N+j
           decide (regularCap n k + 4*(a*n+b) ≤ 4*szabo n) && good k a b N j

private theorem good_sound {k a b N j : ℕ} (hp : good k a b N j = true)
    (hn : N ≤ n) (hm : n < N+j) : regularCap n k + 4*(a*n+b) ≤ 4*szabo n := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [good,Bool.and_eq_true] at hp
    by_cases he : n=N+j
    · subst n; exact of_decide_eq_true hp.1
    exact ih hp.2 (by omega)

set_option maxHeartbeats 200000000
set_option maxRecDepth 32000

private theorem cert4 : good 3 19 0 250 119 = true := by decide +kernel
private theorem cert5 : good 5 26 1 300 69 = true := by decide +kernel
private theorem cert5low : good 5 21 1 250 50 = true := by decide +kernel

theorem Second.lagoon_small (h : Witness F n c B) (r : Second F c u Y)
    (hn : 250 ≤ n) (hm : n ≤ 368) (hk : Y.card ≤ B.card) (hl : B.card ≤ 2*Y.card)
    (hy : Y.card ≤ 5) (hi : n < 300 → B.card ≤ 5) : F.card ≤ szabo n := by
  have hh := r.lagoon_count h hk hl (by omega)
  have ht := split_regular F
  by_cases he : Y.card ≤ 4
  · have h₁ := h.bare_mill_cap
    have h₂ := good_sound cert4 hn (by omega)
    have h₃ := h.tiny_small
    have h₄ : (Y.card-1)^2+B.card ≤ 17 :=
      (Nat.add_le_add (Nat.pow_le_pow_left (show Y.card-1 ≤ 3 by omega) _) (show B.card ≤ 8 by omega)).trans (by decide)
    have h₅ := Nat.mul_le_mul_right n h₄
    omega
  have h₁ := r.regular_cap h (le_of_lt (by decide : 2 < (5:ℕ))) (by omega) hk
  have h₃ := r.hit_pair_tiny h hk (by omega)
  have hv : (Y.card-1)^2=16 := by rw [show Y.card=5 by omega]; decide
  by_cases hz : n < 300
  · have h₂ := good_sound cert5low hn (by omega)
    have h₄ := Nat.mul_le_mul_right n (show (Y.card-1)^2+B.card ≤ 21 by have := hi hz; omega)
    omega
  have h₂ := good_sound cert5 (by omega : 300 ≤ n) (by omega)
  have h₄ := Nat.mul_le_mul_right n (show (Y.card-1)^2+B.card ≤ 26 by omega)
  omega
end WorstPoint

end
end Conjectures.Erdos272
