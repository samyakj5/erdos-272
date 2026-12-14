module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Conjectures.Erdos272.Pairs

/-! Two explicit estimates for sums of reciprocal squares. All sums are finite. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


def possiblePrime (a : ℕ) : Prop := 2 ≤ a ∧
  (a = 2 ∨ a = 3 ∨ (a % 2 = 1 ∧ a % 3 ≠ 0))

instance (a : ℕ) : Decidable (possiblePrime a) := by unfold possiblePrime; infer_instance

def sieve (n : ℕ) := (range (n+1)).filter possiblePrime

@[simp] theorem mem_sieve {a n : ℕ} : a ∈ sieve n ↔ a ≤ n ∧ possiblePrime a := by
  simp [sieve]

theorem sieve_lb {a n : ℕ} (h : a ∈ sieve n) : 2 ≤ a := (mem_sieve.mp h).2.1

theorem prime_sieve {a n : ℕ} (hp : a.Prime) (ha : a ≤ n) : a ∈ sieve n := by
  rw [mem_sieve]
  refine ⟨ha,hp.two_le,?_⟩
  have h := hp.eq_two_or_odd
  by_cases he : 3 < a
  · have hn := (Nat.prime_def_lt'.mp hp).2 3 (by decide) he
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    omega
  · have := hp.two_le
    omega

def wt (a : ℕ) : ℚ := 1 / (a : ℚ)^2

theorem wt_nonneg (a : ℕ) : 0 ≤ wt a := div_nonneg zero_le_one (sq_nonneg _)

theorem wt_union (s t : Finset ℕ) :
    ∑ a ∈ s ∪ t, wt a ≤ (∑ a ∈ s, wt a) + ∑ a ∈ t, wt a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => wt_nonneg i)

theorem wt_mono {s t : Finset ℕ} (h : s ⊆ t) : ∑ a ∈ s, wt a ≤ ∑ a ∈ t, wt a :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => wt_nonneg i)

private theorem tail_six (n a : ℕ) (ha : 0 < a) :
    ∑ x ∈ (range n).image (fun j => 6*j+a+3), wt x ≤ 1/(6*(a : ℚ)) := by
  let f (j : ℕ) : ℚ := 1/(6*(6*j+(a : ℚ)))
  refine (sum_image_le_of_nonneg (fun x _ => wt_nonneg x)).trans ?_
  refine le_trans (b := ∑ j ∈ range n, (f j - f (j+1))) (sum_le_sum ?_) ?_
  · intro i _
    dsimp [f,wt]
    push_cast
    have h : (0:ℚ) < a := by exact_mod_cast ha
    have : 0 ≤ (i : ℚ) := by positivity
    field_simp
    linarith
  · rw [sum_range_sub']
    have h : 0 ≤ f n := by dsimp [f]; exact div_nonneg zero_le_one (by positivity)
    simpa [f] using sub_le_self (f 0) h

theorem sieve_sum (n : ℕ) : ∑ a ∈ sieve n, wt a ≤ 23/50 := by
  let A : Finset ℕ := {2,3,5,7}
  let L := (range n).image (fun j => 6*j+8+3)
  let R := (range n).image (fun j => 6*j+10+3)
  have sub : sieve n ⊆ A ∪ (L ∪ R) := by
    intro a ha
    rw [mem_sieve,possiblePrime] at ha
    simp only [A,L,R,mem_union,mem_insert,mem_singleton,mem_image,mem_range]
    by_cases h : a < 11
    · left; omega
    right
    have hmod : a % 6 = 1 ∨ a % 6 = 5 := by
      have h2 : a % 6 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]; omega
      have h3 : a % 6 % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]; omega
      have hb := Nat.mod_lt a (by decide : 0 < 6)
      generalize a % 6 = j at *
      clear ha h
      revert h2 h3
      interval_cases j <;> decide
    by_cases h' : a % 6 = 5
    · left; exact ⟨(a-11)/6,by omega,by omega⟩
    · right; exact ⟨(a-13)/6,by omega,by omega⟩
  refine (wt_mono sub).trans ((wt_union A (L ∪ R)).trans ?_)
  have hL : ∑ x ∈ L, wt x ≤ 1/(6*(8:ℚ)) := by
    simpa [L] using tail_six n 8 (by decide)
  have hR : ∑ x ∈ R, wt x ≤ 1/(6*(10:ℚ)) := by
    simpa [R] using tail_six n 10 (by decide)
  refine (add_le_add le_rfl ((wt_union L R).trans (add_le_add hL hR))).trans ?_
  norm_num [A,wt]

theorem series_sum (n : ℕ) : ∑ a ∈ Icc 1 n, wt a ≤ 5/3 := by
  let A : Finset ℕ := {1,2,3,4,5}
  let R := (range n).image (fun j => j+6)
  have sub : Icc 1 n ⊆ A ∪ R := by
    intro a ha
    simp only [mem_Icc] at ha
    simp only [A,R,mem_union,mem_insert,mem_singleton,mem_image,mem_range]
    by_cases h : a < 6
    · left; omega
    right; exact ⟨a-6,by omega,by omega⟩
  have hR : ∑ a ∈ R, wt a ≤ 1/5 := by
    let f (j : ℕ) : ℚ := 1/(j+5 : ℚ)
    refine (sum_image_le_of_nonneg (fun x _ => wt_nonneg x)).trans ?_
    refine le_trans (b := ∑ j ∈ range n, (f j - f (j+1))) (sum_le_sum ?_) ?_
    · intro i _
      dsimp [f,wt]
      push_cast
      rw [add_assoc,show (1:ℚ)+5 = 6 by norm_num]
      have : 0 ≤ (i : ℚ) := by positivity
      field_simp
      linarith
    · rw [sum_range_sub']
      have h : 0 ≤ f n := by dsimp [f]; exact div_nonneg zero_le_one (by positivity)
      simpa [f] using sub_le_self (f 0) h
  refine (wt_mono sub).trans ((wt_union A R).trans ((add_le_add le_rfl hR).trans ?_))
  norm_num [A,wt]

theorem sq_mass {w : ℕ} (m : ℕ → ℕ)
    (hm : ∀ a ∈ sieve w, m a * a ≤ w) :
    50 * (∑ a ∈ sieve w, (m a)^2) ≤ 23 * w^2 := by
  have h : (∑ a ∈ sieve w, (m a : ℚ)^2) ≤ (23/50) * (w : ℚ)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (sieve_sum w) (sq_nonneg (w : ℚ)))
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    have hp : (0:ℚ) < a := by exact_mod_cast (show 0 < a by have := sieve_lb ha; omega)
    have k : (m a : ℚ) * a ≤ w := by exact_mod_cast hm a ha
    have h' := pow_le_pow_left₀ (by positivity) k 2
    rw [mul_pow] at h'
    unfold wt
    field_simp
    linarith
  have h' : (50:ℚ) * (∑ a ∈ sieve w, (m a : ℚ)^2) ≤ 23 * (w : ℚ)^2 := by linarith
  exact_mod_cast h'

end
end Conjectures.Erdos272
