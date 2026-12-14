module

public import Conjectures.Erdos272.Tails

/-! Summing the grid costs. Intervals, rooted progressions and other steps are counted separately. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}


def suffix (A : Family) (n k : ℕ) : ℚ :=
  ∑ d ∈ Icc k n, ((byStep A d).card:ℚ)

theorem suffix_step (A : Family) (h : k ≤ n) :
    suffix A n k = (byStep A k).card + suffix A n (k+1) :=
  remove_first h (fun d => (byStep A d).card)

theorem all_steps (hb : Inside n F) (ha : A ⊆ regular F) :
    (A.card:ℚ) = suffix A n 1 := by
  have he : A.card = ∑ d ∈ Icc 1 n, (byStep A d).card := by
    apply card_eq_sum_card_fiberwise (f := step)
    intro S hS
    obtain ⟨h,hp,hm⟩ := mem_regular.mp (ha hS)
    exact mem_Icc.mpr ⟨hp.line.pos,(hp.line.step_lt (hb h) (by omega)).le⟩
  unfold suffix; exact_mod_cast he

theorem split_regular_AP (F : Family) (c : ℕ) :
    ((regular F).card : ℚ) = (rootedAP F c).card + ((avoidingAP F c).card : ℚ) := by
  unfold rootedAP avoidingAP
  exact_mod_cast (split_through (regular F) c).symm

theorem Scene.split_first (h : Scene F n t c p B) :
    ((regular F).card:ℚ) = (byStep (rootedAP F c) 1).card + ((intervals F c).card:ℚ) +
      suffix (regular F) n 2 := by
  rw [all_steps h.inside Subset.rfl,suffix_step _ h.size.npos]
  have he := beam_split F c 1
  unfold beam at he
  rw [he,Nat.cast_add]; rfl

theorem Scene.split_others (h : Scene F n t c p B) :
    ((avoidingAP F c).card:ℚ) = (intervals F c).card + suffix (avoidingAP F c) n 2 := by
  rw [all_steps (A := avoidingAP F c) h.inside (avoids_sub (regular F) c),suffix_step _ h.size.npos]
  rfl

theorem Size.err_single (h : Size n t) : 10*((n:ℚ)+1) ≤ noise n := by
  have hp : (1:ℚ) ≤ n := by exact_mod_cast h.npos
  linarith only [h.low_noise,hp]

theorem Scene.beam_suffix (h : Scene F n t c p B) (hk : 0 < k) :
    suffix (regular F) n k ≤ rect n c p * (∑ d ∈ Icc k n, wt d) +
      (1-lam c p)*(∑ d ∈ Icc k n, slant n (extent B) d) + noise n := by
  have he := sum_le_sum (s := Icc k n) (fun d hd =>
    h.beam_cost (hk.trans_le (mem_Icc.mp hd).1))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at he
  exact he.trans (add_le_add (le_refl _) (h.size.tail_noise hk))

theorem Scene.after_one (h : Scene F n t c p B) :
    suffix (regular F) n 2 ≤ (2/3)*rect n c p +
      (1-lam c p)*(21/25)*(gap n (extent B))^2 + noise n := by
  have h1 := mul_le_mul_of_nonneg_left (tail_wt_two h.size.npos) h.rect_nonneg
  have h2 := mul_le_mul_of_nonneg_left h.tail_two (sub_nonneg.mpr h.weight.2.1)
  linarith only [h1,h2,h.beam_suffix (by decide : 0 < 2)]

theorem Scene.after_one_long (h : Scene F n t c p B) (hl : Long n B) :
    suffix (regular F) n 2 ≤ (2/3)*rect n c p +
      (gap n (extent B))^2/2 + noise n := by
  have h1 := mul_le_mul_of_nonneg_left (tail_wt_two h.size.npos) h.rect_nonneg
  have h2 := h.beam_suffix (by decide : 0 < 2)
  rw [h.tail_long hl] at h2
  linarith only [h1,h2,mul_nonneg h.weight.1 (sq_nonneg (gap n (extent B)))]

theorem Scene.after_two (h : Scene F n t c p B) (hl : Long n B) :
    suffix (regular F) n 3 ≤ (5/12)*rect n c p + noise n := by
  have h1 := mul_le_mul_of_nonneg_left (tail_wt_three (by have := h.size.huge; omega : 2 ≤ n))
    h.rect_nonneg
  have h2 := h.beam_suffix (by decide : 0 < 3)
  rw [h.tail_three hl] at h2
  linarith only [h1,h2]

theorem Scene.two_cost (h : Scene F n t c p B) :
    ((byStep (avoidingAP F c) 2).card:ℚ) ≤ (gap n (extent B))^2/2 + noise n := by
  have hu := h.avoid_cost (by decide : 0 < 2)
  rw [slant_two] at hu
  linarith only [hu,err_le n 2,h.size.err_single,Nat.cast_nonneg (α:=ℚ) n]

theorem Scene.avoid_suffix (h : Scene F n t c p B) :
    suffix (avoidingAP F c) n 2 ≤ (∑ d ∈ Icc 2 n, slant n (extent B) d) + noise n := by
  have he := sum_le_sum (s := Icc 2 n) (fun d hd =>
    h.avoid_cost (show 0 < d from lt_of_lt_of_le (by decide) (mem_Icc.mp hd).1))
  rw [sum_add_distrib,← mul_sum] at he
  apply he.trans
  apply add_le_add (le_refl _)
  have hp : 0 ≤ ∑ d ∈ Icc 2 n, (roundErr n d:ℚ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  linarith only [hp,h.size.tail_noise (by decide : 0 < 2)]

theorem Scene.avoid_long (h : Scene F n t c p B) (hl : Long n B) :
    ((avoidingAP F c).card:ℚ) ≤ (intervals F c).card + (gap n (extent B))^2/2 + noise n := by
  rw [h.split_others,add_assoc]
  exact add_le_add (le_refl _) (by rw [← h.tail_long hl]; exact h.avoid_suffix)

theorem Scene.rooted_cost (h : Scene F n t c p B) :
    ((rootedAP F c).card:ℚ) ≤ 5/3*rect n c p + noise n := by
  have he : ∀ d ∈ Icc 1 n, ((byStep (rootedAP F c) d).card:ℚ) ≤
      rect n c p * wt d + 3*roundErr n d := by
    intro d hd
    have ha : byStep (rootedAP F c) d ⊆ leftCol F c d := by
      intro S hs
      obtain ⟨hr,hstep⟩ := mem_byStep.mp hs
      obtain ⟨ht,hc⟩ := mem_through.mp hr
      exact mem_leftCol.mpr ⟨mem_beam.mpr ⟨ht,hstep⟩,lo_le hc⟩
    exact (Nat.cast_le.mpr (card_le_card ha)).trans (h.left_cost (mem_Icc.mp hd).1)
  have hu := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hu
  rw [all_steps (A := rootedAP F c) h.inside (through_sub (regular F) c)]
  have hn := h.size.tail_noise Nat.one_pos
  have hp : 0 ≤ ∑ d ∈ Icc 1 n, (roundErr n d:ℚ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  apply hu.trans
  linarith only [mul_le_mul_of_nonneg_left (series_sum n) h.rect_nonneg,hn,hp]

theorem Scene.close_out (h : Scene F n t c p B) (hl : Long n B)
    (hh : 249*n ≤ 250*extent B) : F.card ≤ base n := by
  apply h.toRooted.finish (card_pos.mpr ⟨B,h.ex⟩)
  have hg : gap n (extent B) = 0 := by
    have h1 : 249*(n:ℚ) ≤ 250*extent B := by exact_mod_cast hh
    exact max_eq_right (by linarith only [h1,Nat.cast_nonneg (α:=ℚ) n])
  have hu := h.avoid_long hl
  have hi := h.interval_weight
  rw [hg] at hu
  unfold cap at hi
  rw [hg] at hi
  have h1 : 249*(n:ℚ) ≤ 250*extent B := by exact_mod_cast hh
  have h2 : (extent B:ℚ) ≤ n := by exact_mod_cast h.width.le
  have hk := pow_le_pow_left₀ (sub_nonneg.mpr h2)
    (show (n:ℚ)-extent B ≤ n/250 by linarith only [h1]) 2
  have hv := mul_nonneg h.weight.1 (sq_nonneg ((n:ℚ)-extent B))
  change 100000*((avoidingAP F c).card:ℚ) ≤ _
  have he := h.size.err_single
  unfold tri at hi
  unfold noise at hu he
  linarith only [hk,hu,hi,hv,he,sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n]

end
end Conjectures.Erdos272
