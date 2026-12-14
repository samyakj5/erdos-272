module

public import Conjectures.Erdos272.PrimeSum

/-! An explicit reciprocal sum bound for the residue sieve, starting at 5000. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace SieveEstimate

def total (s : Finset ℕ) : ℚ := ∑ p ∈ s, (1:ℚ)/p

theorem nonneg (s : Finset ℕ) : 0 ≤ total s :=
  sum_nonneg fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg i)

theorem mono {s t : Finset ℕ} (h : s ⊆ t) : total s ≤ total t :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => div_nonneg zero_le_one (Nat.cast_nonneg i))

theorem union (s t : Finset ℕ) : total (s ∪ t) ≤ total s + total t := by
  unfold total
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (nonneg _)

theorem double {m : ℕ} (hm : 0 < m) : total (Icc 1 (2*m)) ≤ total (Icc 1 m) + 1 := by
  have sub : Icc 1 (2*m) ⊆ Icc 1 m ∪ Ioc m (2*m) := by
    intro a ha
    simp only [mem_Icc,mem_Ioc,mem_union] at ha ⊢
    omega
  refine (mono sub).trans ((union ..).trans (add_le_add le_rfl ?_))
  refine le_trans (b := ∑ _i ∈ Ioc m (2*m), (1:ℚ)/m) (sum_le_sum ?_) ?_
  · intro i hi
    have h := (mem_Ioc.mp hi).1
    have ht : (m:ℚ) < i := by exact_mod_cast h
    have h' : (0:ℚ) < m := by exact_mod_cast hm
    have h'' := h'.trans ht
    field_simp
    exact ht.le
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*m-m = m by omega]
    have h' : (0:ℚ) < m := by exact_mod_cast hm
    field_simp
    exact le_rfl

theorem harmonic (k : ℕ) : total (Icc 1 (2^k)) ≤ (k:ℚ)+1 := by
  induction k with
  | zero => norm_num [total]
  | succ k ih =>
    rw [pow_succ',Nat.cast_succ]
    exact (double (by positivity)).trans (add_le_add ih le_rfl)

theorem scaled {k m : ℕ} (f : ℕ → ℕ) (hk : 0 < k)
    (hf : ∀ i : ℕ, 1 ≤ i → k*i ≤ f i) :
    total ((Icc 1 m).image f) ≤ (1:ℚ)/k * total (Icc 1 m) := by
  unfold total
  rw [mul_sum]
  refine (sum_image_le_of_nonneg (fun x _ => div_nonneg zero_le_one
    (Nat.cast_nonneg x))).trans (sum_le_sum ?_)
  intro i hi
  have h := (mem_Icc.mp hi).1
  have h' : (k:ℚ) * i ≤ f i := by exact_mod_cast hf i h
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hi' : (0:ℚ) < i := by exact_mod_cast (show 0 < i from h)
  have hf' := lt_of_lt_of_le (mul_pos hk' hi') h'
  field_simp
  linarith

theorem start : total (sieve 5000) ≤ 5 := by
  let A : Finset ℕ := {2,3}
  let L := (Icc 1 1024).image (fun j : ℕ => 6*j-1)
  let R := (Icc 1 1024).image (fun j : ℕ => 6*j+1)
  have sub : sieve 5000 ⊆ A ∪ (L ∪ R) := by
    intro a ha
    rw [mem_sieve,possiblePrime] at ha
    simp only [A,L,R,mem_union,mem_insert,mem_singleton,mem_image,mem_Icc]
    by_cases h : a < 5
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
    rcases hmod with h'|h'
    · right; exact ⟨a/6,by omega,by omega⟩
    · left; exact ⟨a/6+1,by omega,by omega⟩
  have hL : total L ≤ (1:ℚ)/5 * total (Icc 1 1024) := scaled (k := 5) (fun i => 6*i-1) (by decide) (by intros; omega)
  have hR : total R ≤ (1:ℚ)/6 * total (Icc 1 1024) := scaled (k := 6) (fun i => 6*i+1) (by decide) (by intros; omega)
  have hA : total A = 5/6 := by norm_num [A,total]
  have hh : total (Icc 1 1024) ≤ 11 := by
    have := harmonic 10
    norm_num at this
    exact this
  refine (mono sub).trans ((union A (L ∪ R)).trans ?_)
  refine (add_le_add le_rfl ((union L R).trans (add_le_add hL hR))).trans ?_
  rw [hA]
  linarith

theorem increment (n : ℕ) :
    total (sieve (n+1)) ≤ total (sieve n) + 1 / ((n:ℚ)+1) := by
  have sub : sieve (n+1) ⊆ sieve n ∪ {n+1} := by
    intro p hp
    rw [mem_sieve] at hp
    rw [mem_union,mem_sieve,mem_singleton]
    by_cases h : p = n+1
    · exact .inr h
    exact .inl ⟨by omega,hp.2⟩
  refine (mono sub).trans ((union ..).trans (add_le_add le_rfl ?_))
  simp [total]

theorem grow {s x : ℚ} (hx : 5000 ≤ x) (h : 200*s^2 ≤ x) :
    200*(s+1/(x+1))^2 ≤ x+1 := by
  have ha : 0 < x+1 := by linarith
  have hs : 800*s ≤ x+800 := by nlinarith [sq_nonneg (s-2)]
  have hr : 1/(x+1) ≤ 1 := by field_simp; linarith
  have hh : (400*s + 200/(x+1)) / (x+1) ≤ 1 := by
    apply (div_le_iff₀ ha).mpr
    rw [show 200/(x+1) = 200*(1/(x+1)) by ring]
    linarith
  rw [show 200*(s+1/(x+1))^2 = 200*s^2 + (400*s + 200/(x+1)) / (x+1) by ring]
  exact add_le_add h hh

end SieveEstimate

theorem small_prime_sum {n : ℕ} (hn : 5000 ≤ n) :
    200 * (∑ p ∈ sieve n, (1:ℚ)/p)^2 ≤ (n:ℚ) := by
  change 200 * (SieveEstimate.total (sieve n))^2 ≤ (n:ℚ)
  induction n, hn using Nat.le_induction with
  | base =>
    have h := pow_le_pow_left₀ (SieveEstimate.nonneg _) SieveEstimate.start 2
    norm_num
    linarith
  | succ n hn ih =>
    rw [Nat.cast_succ]
    have h := pow_le_pow_left₀ (SieveEstimate.nonneg _) (SieveEstimate.increment n) 2
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 200)).trans
      (SieveEstimate.grow (by exact_mod_cast hn) ih)

end
end Conjectures.Erdos272
