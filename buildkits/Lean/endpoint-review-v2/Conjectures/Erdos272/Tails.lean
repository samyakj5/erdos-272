module

public import Conjectures.Erdos272.Intervals

/-! Explicit finite sums over the remaining steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}


def Long (n : ℕ) (B : Block) := 2*n ≤ 5*extent B
def coeff (d : ℕ) : ℚ := (12/d-1)/5

theorem remove_first (h : k ≤ n) (f : ℕ → ℚ) :
    ∑ i ∈ Icc k n, f i = f k + ∑ i ∈ Icc (k+1) n, f i := by
  rw [show Icc k n = insert k (Icc (k+1) n) by
    ext x; rw [mem_Icc,mem_insert,mem_Icc]; omega,sum_insert (by simp)]

theorem tail_wt_two (hn : 1 ≤ n) : ∑ d ∈ Icc 2 n, wt d ≤ 2/3 := by
  have h := series_sum n
  rw [remove_first hn,show wt 1 = 1 by norm_num [wt]] at h
  linarith

theorem tail_wt_three (hn : 2 ≤ n) : ∑ d ∈ Icc 3 n, wt d ≤ 5/12 := by
  have h := tail_wt_two (show 1 ≤ n by omega)
  rw [remove_first hn,show wt 2 = 1/4 by norm_num [wt]] at h
  linarith

theorem coeff_sum : ∑ d ∈ Icc 2 11, (coeff d)^2 / 2 ≤ 21/25 := by
  rw [show Icc 2 11 = ({2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
  norm_num [coeff]

theorem Scene.small_slant (h : Scene F n t c p B) (hd : d ∈ Icc 2 11) :
    slant n (extent B) d ≤ ((coeff d)^2/2)*(gap n (extent B))^2 := by
  have h1 : (2:ℚ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
  have h2 : (d:ℚ) ≤ 11 := by exact_mod_cast (mem_Icc.mp hd).2
  have hd' : (0:ℚ) < d := by linarith
  have hl : (n:ℚ) ≤ 12*extent B := by exact_mod_cast h.lower
  have hc : 0 ≤ coeff d := by
    unfold coeff
    have := (le_div_iff₀ hd').mpr (show (1:ℚ)*d ≤ 12 by linarith)
    linarith
  have ht : max ((n:ℚ)/d-extent B) 0 ≤ coeff d * gap n (extent B) := by
    apply max_le _ (mul_nonneg hc (gap_nonneg ..))
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
    have hh := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h1)
    unfold coeff
    field_simp
    linarith only [hh]
  have hh := pow_le_pow_left₀ (le_max_right _ _) ht 2
  rw [mul_pow] at hh
  unfold slant
  linarith only [hh]

theorem slant_zero (hb : n ≤ k*d) (hd : 0 < d) : slant n k d = 0 := by
  have h : (n:ℚ)/d ≤ k := (div_le_iff₀ (by exact_mod_cast hd)).mpr (by exact_mod_cast hb)
  unfold slant
  rw [max_eq_right (sub_nonpos.mpr h)]
  norm_num

theorem Scene.tail_two (h : Scene F n t c p B) :
    ∑ d ∈ Icc 2 n, slant n (extent B) d ≤ 21/25*(gap n (extent B))^2 := by
  have he : ∑ d ∈ Icc 2 11, slant n (extent B) d = ∑ d ∈ Icc 2 n, slant n (extent B) d := by
    apply sum_subset (Icc_subset_Icc le_rfl (by have := h.size.huge; omega))
    intro d hd hn
    rw [mem_Icc] at hd hn
    apply slant_zero _ (by omega)
    rw [mul_comm]
    exact h.lower.trans (Nat.mul_le_mul_right _ (by omega))
  rw [← he]
  apply (sum_le_sum (fun d hd => h.small_slant hd)).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right coeff_sum (sq_nonneg _)

theorem Scene.tail_three (_h : Scene F n t c p B) (hl : Long n B) :
    ∑ d ∈ Icc 3 n, slant n (extent B) d = 0 := by
  apply sum_eq_zero
  intro d hd
  have hv := (mem_Icc.mp hd).1
  apply slant_zero _ (by omega)
  unfold Long at hl
  exact (show n ≤ extent B * 3 by omega).trans (Nat.mul_le_mul_left _ hv)

theorem slant_two (n k : ℕ) : slant n k 2 = (gap n k)^2/2 := by
  norm_num [slant,gap]

theorem Scene.tail_long (h : Scene F n t c p B) (hl : Long n B) :
    ∑ d ∈ Icc 2 n, slant n (extent B) d = (gap n (extent B))^2/2 := by
  rw [remove_first (by have := h.size.huge; omega : 2 ≤ n),slant_two,h.tail_three hl,add_zero]

theorem Size.tail_noise (h : Size n t) (hk : 0 < k) :
    7*(∑ d ∈ Icc k n, (roundErr n d:ℚ)) ≤ noise n := by
  have hr : ∑ d ∈ Icc k n, roundErr n d ≤ 2*n*t :=
    (sum_le_sum_of_subset (Icc_subset_Icc hk le_rfl)).trans h.round_sum
  have h1 : ∑ d ∈ Icc k n, (roundErr n d:ℚ) ≤ 2*(n:ℚ)*t := by exact_mod_cast hr
  linarith only [h1,h.noisy,show (0:ℚ) ≤ (n:ℚ)*t by positivity]

end
end Conjectures.Erdos272
