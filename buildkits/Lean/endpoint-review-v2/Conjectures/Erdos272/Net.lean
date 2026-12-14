module

public import Conjectures.Erdos272.Profit

/-! The complete payment inequality for an interval avoider, summed over all steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}

variable {l r m : ℕ} {P Q V : Pool} {u v : Pair}


theorem Scene.primitive_step (h : Scene F n t c p B) (hb : step B = 1) (hd : 0 < d) :
    ((byStep (rootedAP F c) d).card:ℚ) ≤ maximumProfit n c p B * wt d +
      6*chargeError n t d + (paid F n c d B).card := by
  by_cases ha : (byStep (rootedAP F c) d).Nonempty
  · obtain ⟨l,m,r,hg⟩ := h.root_frame ha
    have he := h.frame_profit hb hg hd
    have hu := h.primitive_fill hb hg hd
    have hl : (l:ℚ)+r ≤ (roundErr n d:ℚ) := by
      have hx := hg.slice.grid_size
        (h.inside.sub ((byStep_sub _ _).trans (rooted_sub ..))) hg.grid hd
      unfold roundErr
      exact_mod_cast hx.trans (Nat.le_succ _)
    linarith only [he,hu,hl,h.size.err_unit d]
  rw [not_nonempty_iff_eq_empty.mp ha,card_empty,Nat.cast_zero]
  exact add_nonneg (add_nonneg (mul_nonneg (profit_nonneg ..) (wt_nonneg _))
    (by unfold chargeError; positivity)) (Nat.cast_nonneg _)

theorem Scene.payment (h : Scene F n t c p B) (hb : step B = 1) :
    ((rootedAP F c).card:ℚ) ≤ 5/3*maximumProfit n c p B + noise n +
      (used F c \ ban n c B).card := by
  have he := sum_le_sum (s := Icc 1 n) (fun d hd => h.primitive_step hb (mem_Icc.mp hd).1)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at he
  have hu : ∑ d ∈ Icc 1 n, ((paid F n c d B).card:ℚ) ≤ (used F c \ ban n c B).card := by
    unfold paid used
    exact_mod_cast tokens_sum (rootedAP F c) c n (ban n c B)
  have ht := mul_le_mul_of_nonneg_left (series_sum n) (show 0 ≤ maximumProfit n c p B from
    profit_nonneg ..)
  rw [all_steps (A := rootedAP F c) h.inside (through_sub ..)]
  exact he.trans (add_le_add (add_le_add (by rwa [mul_comm _ (5/3)] at ht) h.size.charge_sum) hu)

theorem Scene.net_bound (h : Scene F n t c p B) (hb : step B = 1) :
    tri n (extent B) ≤ 5/3*maximumProfit n c p B + cap ((n:ℚ)-c) (extent B) +
      (gap n (extent B))^2/2 + 4*noise n := by
  have he := h.toRooted.single h.ex
  have hs := split_regular_AP F c
  have hg := h.avoid_long h.is_long
  have hi := h.interval_cap (h.on_right hb)
  linarith only [he,hs,hg,hi,h.payment hb,h.size.err_single,Nat.cast_nonneg (α:=ℚ) n]

end
end Conjectures.Erdos272
