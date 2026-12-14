module

public import Conjectures.Erdos272.CliffBudget

/-! A kernel-computable upper bound for the omitted-pair charges. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Cliff
open scoped Classical
open Rank (early rank)
variable {n m N M k t p q i j v d e g r s a b : ℕ}
variable {F G : Family} {S T U V B C : Block} {x y z w : ℤ}

open ShortBound
def test (k i p : ℕ) : ℕ → Bool
  | 0 => false
  | q+1 => decide (2 ≤ q+1 ∧ (q+1).Prime ∧ q+1 ∣ i ∧ i+(i/(q+1))*(p-1) < k) ||
      test k i p q

theorem test_iff (q : ℕ) :
    test k i p q = true ↔ ∃ q' ∈ Icc 2 q, q'.Prime ∧ q' ∣ i ∧ i+(i/q')*(p-1)<k := by
  induction q with
  | zero => simp [test]
  | succ q ih =>
    rw [test,Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (h|⟨u,hu,hh⟩)
      · exact ⟨q+1,mem_Icc.mpr ⟨h.1,le_rfl⟩,h.2⟩
      exact ⟨u,Icc_subset_Icc (le_refl _) (Nat.le_succ _) hu,hh⟩
    rintro ⟨u,hu,hh⟩
    obtain ⟨hl,ht⟩ := mem_Icc.mp hu
    by_cases he : u=q+1
    · subst u
      exact .inl ⟨hl,hh⟩
    exact .inr ⟨u,mem_Icc.mpr ⟨hl,by omega⟩,hh⟩

def spot (k t p a b i : ℕ) :=
  max (if test k i p (p-1) then t else 0)
    (if i*p < k then min t a + min t (b-i) else 0)

theorem spot_eq (k t p a b i : ℕ) : spot k t p a b i = cost k t i a (b-i) p := by
  have ht : test k i p (p-1) = true ↔ holeFlag k i p := test_iff _
  unfold cost spot
  simp only [ht]

def subtotal (k t p a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => subtotal k t p a b i + spot k t p a b (i+1)

theorem subtotal_eq (j : ℕ) :
    subtotal k t p a b j = ∑ i ∈ Icc 1 j, cost k t i a (b-i) p := by
  induction j with
  | zero => simp [subtotal]
  | succ j ih => rw [sum_Icc_succ_top (by omega),subtotal,ih,spot_eq]

def side (k t p a b : ℕ) := subtotal k t p a b (min b ((k-1)/2))

def fromBoth (k t p m i : ℕ) :=
  side k t p i (m-i) + side k t p (m-i) i

def scan (k t p m : ℕ) : ℕ → ℕ
  | 0 => fromBoth k t p m 0
  | i+1 => max (scan k t p m i) (fromBoth k t p m (i+1))

theorem scan_ge (h : i ≤ j) : fromBoth k t p m i ≤ scan k t p m j := by
  induction j with
  | zero =>
    have : i=0 := by omega
    rw [this,scan]
  | succ j ih =>
    rw [scan]
    by_cases he : i = j+1
    · rw [he]; exact le_max_right ..
    exact (ih (by omega)).trans (le_max_left ..)

theorem scan_bound (k t p m : ℕ) : rack k t p m ≤ scan k t p m m := by
  apply Finset.sup_le
  intro i hi
  have h := scan_ge (k:=k) (t:=t) (p:=p) (m:=m) (mem_Icc.mp hi).2
  simpa only [fromBoth,side,subtotal_eq,panel] using h

theorem large_zero (h : k ≤ p) (m t : ℕ) : rack k t p m = 0 := by
  have h₀ (a b : ℕ) : panel k t p a b = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := (mem_Icc.mp hi).1
    have he : ¬ holeFlag k i p := by
      rintro ⟨q,hq,hp,hd,hg⟩
      have hh := Nat.div_pos (Nat.le_of_dvd hi' hd) (by have := (mem_Icc.mp hq).1; omega : 0 < q)
      have := Nat.mul_le_mul_right (p-1) hh
      omega
    have hg : ¬ i*p<k := by have := Nat.mul_le_mul_right p hi'; omega
    simp only [cost,ite_eq_right he,ite_eq_right hg,max_self]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro i _
  simp [h₀]

def gather (k t m r : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => gather k t m r p + (if p+1 ∣ r ∧ (p+1).Prime then scan k t (p+1) m m else 0)

def toll (M k t : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => toll M k t r + gather k t ((M-1)/(r+1)) (r+1) (k-1)

theorem gather_eq (k t m r a : ℕ) : gather k t m r a =
    ∑ p ∈ Icc 1 a, if p ∣ r ∧ p.Prime then scan k t p m m else 0 := by
  induction a with
  | zero => simp [gather]
  | succ a ih => rw [gather,sum_Icc_succ_top (by omega),ih]

theorem toll_eq (M k t a : ℕ) :
    toll M k t a = ∑ r ∈ Icc 1 a, gather k t ((M-1)/r) r (k-1) := by
  induction a with
  | zero => simp [toll]
  | succ a ih => rw [toll,sum_Icc_succ_top (by omega),ih]

theorem reserve_le (M k t : ℕ) : reserve M k t ≤ toll M k t M := by
  rw [toll_eq]
  apply sum_le_sum
  intro r hr
  let P := r.primeFactors.filter (fun p => p < k)
  have he : ∑ p ∈ P, rack k t p ((M-1)/r) =
      ∑ p ∈ r.primeFactors, rack k t p ((M-1)/r) := by
    apply sum_subset (filter_subset ..)
    intro p hp hn
    exact large_zero (le_of_not_gt (fun he => hn (mem_filter.mpr ⟨hp,he⟩))) _ _
  have hi : P ⊆ Icc 1 (k-1) := by
    intro p hp
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,by omega⟩
  rw [← he,gather_eq]
  apply le_trans _ (sum_le_sum_of_subset hi)
  apply sum_le_sum
  intro p hp
  obtain ⟨hp,hk⟩ := mem_filter.mp hp
  rw [ite_eq_left (show p ∣ r ∧ p.Prime from
    ⟨Nat.dvd_of_mem_primeFactors hp,Nat.prime_of_mem_primeFactors hp⟩)]
  exact scan_bound ..

theorem scaled (hn : N ≤ n) (ht : toll M k t M * unit ≤ t*v*N^2) :
    reserve M k t * unit ≤ t*v*n^2 := by
  exact ((Nat.mul_le_mul_right _ (reserve_le M k t)).trans ht).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))

end PairRay.Cliff

end
end Conjectures.Erdos272
