module
public import Bridge

@[expose] public section
namespace Erdos272
open Filter Asymptotics Finset

/-- Exact equality on a tail suffices for the open asymptotic variant. -/
theorem strong_of_tail {N₀ : ℕ}
    (ht : ∀ N ≥ N₀, maxArithInterCard N = erdos_272.answer N) :
    (fun N ↦ (maxArithInterCard N - N ^ 2 / 2 : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (1 : ℕ)] with n hn hpos
  have hid : n * (n-1) + n = n*n := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  have hh := ht n hn
  rw [erdos_272.answer,Nat.choose_two_right] at hh
  have lo : n*n ≤ 2 * maxArithInterCard n + 2*n := by omega
  have hi : 2 * maxArithInterCard n ≤ n*n + 2*n := by omega
  have loR : (n:ℝ)*n ≤ 2*(maxArithInterCard n:ℝ) + 2*n := by exact_mod_cast lo
  have hiR : 2*(maxArithInterCard n:ℝ) ≤ (n:ℝ)*n + 2*n := by exact_mod_cast hi
  simp only [Real.norm_eq_abs, one_mul, Nat.abs_cast]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- This is the exact remaining prerequisite given the two verified outer ranges. -/
theorem missing_range_iff
    (ho : ∀ n : ℕ, 1 ≤ n → (n ≤ 20 ∨ 300 ≤ n) →
      IsGreatest (indexedSizes n) (n.choose 2 + (n+3)/4)) :
    (∀ N ≥ 1, maxArithInterCard N = erdos_272.answer N) ↔
    ∀ n : ℕ, 21 ≤ n → n ≤ 299 → IsGreatest (indexedSizes n) (n.choose 2 + (n+3)/4) := by
  rw [full_statement_equiv]
  constructor
  · exact fun h n hl _ => h n (by omega)
  intro hm n hn
  by_cases hr : n ≤ 20 ∨ 300 ≤ n
  · exact ho n hn hr
  exact hm n (by omega) (by omega)

end Erdos272
