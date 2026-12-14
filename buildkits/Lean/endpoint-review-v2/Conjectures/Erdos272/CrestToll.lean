module

public import Conjectures.Erdos272.HitApply

/-! Use the exact number of partners possible at the upper endpoint of a short board interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.CrestPrime
open RayErrors ShortBound
open RankPrime (depth total)

variable {n M N r u k K p : ℕ}

def rate (N M K r p : ℕ) : ℕ :=
  min (Descent.rate M r) (scale*min ((M-1)/r-1) (depth K p)/N+1)

def gather (N M K r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => gather N M K r j +
      (if j+1 ∣ r ∧ (j+1).Prime then rate N M K r (j+1) else 0)

def toll (N M K : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => toll N M K r + 2*gather N M K (r+1) (K-1)

theorem gather_eq (N M K r m : ℕ) :
    gather N M K r m = ∑ p ∈ Icc 1 m, if p ∣ r ∧ p.Prime then rate N M K r p else 0 := by
  induction m with
  | zero => simp [gather]
  | succ m ih => rw [sum_Icc_succ_top (by omega),gather,ih]

theorem toll_eq (N M K m : ℕ) :
    toll N M K m = ∑ r ∈ Icc 1 m, 2*gather N M K r (K-1) := by
  induction m with
  | zero => simp [toll]
  | succ m ih => rw [sum_Icc_succ_top (by omega),toll,ih]

theorem depth_mono (hk : k ≤ K) : depth k p ≤ depth K p :=
  Nat.add_le_add (min_le_min (Nat.div_le_div_right (Nat.sub_le_sub_right hk 1))
    (Nat.sub_le_sub_right hk p)) (Nat.div_le_div_right (Nat.sub_le_sub_right hk 1))

theorem rate_bound (hp : 0 < N) (hl : N ≤ n) (hn : n ≤ M) (hk : k ≤ K) (r p : ℕ) :
    scale * min ((n-1)/r-1) (depth k p) ≤ rate N M K r p*n := by
  rw [rate,min_mul_of_nonneg _ _ (Nat.zero_le n)]
  apply le_min
  · exact (Nat.mul_le_mul_left _ (min_le_left ..)).trans (Descent.rate_bound hn r)
  refine (Nat.mul_le_mul_left _ (min_le_min (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le_sub_right hn _)) _) (depth_mono hk))).trans ?_
  apply le_trans _ (Nat.mul_le_mul_left _ hl)
  rw [add_mul,one_mul]
  exact Nat.le_of_lt (Nat.lt_div_mul_add hp)

theorem gather_bound (hp : 0 < N) (hl : N ≤ n) (hn : n ≤ M) (hk : k ≤ K) (r : ℕ) :
    (∑ p ∈ r.primeFactors, RankPrime.cap n k r p) * scale ≤ 2*gather N M K r (K-1) * n := by
  let P := r.primeFactors.filter (fun p => p < K)
  have he : ∑ p ∈ P, RankPrime.cap n k r p = ∑ p ∈ r.primeFactors, RankPrime.cap n k r p := by
    apply sum_subset (filter_subset ..)
    intro p hp hn
    have hh : K ≤ p := le_of_not_gt (fun he => hn (mem_filter.mpr ⟨hp,he⟩))
    have h0 := (Nat.prime_of_mem_primeFactors hp).pos
    have hx : k-1 < p := by omega
    simp [RankPrime.cap,depth,Nat.sub_eq_zero_of_le (hk.trans hh),Nat.div_eq_of_lt hx]
  have hi : P ⊆ Icc 1 (K-1) := by
    intro p hp
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,by omega⟩
  rw [← he,gather_eq]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hi)))
  rw [sum_mul,mul_sum,sum_mul]
  apply sum_le_sum
  intro p hp'
  have hp' := (mem_filter.mp hp').1
  rw [ite_eq_left (show p ∣ r ∧ p.Prime from ⟨Nat.dvd_of_mem_primeFactors hp',
    Nat.prime_of_mem_primeFactors hp'⟩)]
  unfold RankPrime.cap
  linarith only [rate_bound hp hl hn hk r p]

theorem toll_bound (hp : 0 < N) (hl : N ≤ n) (hn : n ≤ M) (hk : k ≤ K) :
    total n k * scale ≤ toll N M K M * n := by
  have hh := sum_le_sum_of_subset (f:=fun r : ℕ => ∑ p ∈ r.primeFactors, RankPrime.cap n k r p)
    (Icc_subset_Icc (le_refl 1) hn)
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [toll_eq,sum_mul,sum_mul]
  exact sum_le_sum (fun r _ => gather_bound hp hl hn hk r)

theorem budget (hp : 0 < N) (hl : N ≤ n) (hn : n ≤ M) (hk : k ≤ K)
    (ht : toll N M K M ≤ u*N) : total n k * unit ≤ u*n^2 := by
  have hg := ht.trans (Nat.mul_le_mul_left u hl)
  rw [sq,← mul_assoc]
  exact (toll_bound hp hl hn hk).trans (Nat.mul_le_mul_right n hg)

end PairRay.CrestPrime
namespace WorstPoint

def crestToll (b : ShortBound.Mid.Policy) (K : ℕ) : Prop :=
  PairRay.CrestPrime.toll b.N b.M K b.M ≤ b.pt*b.N

end WorstPoint
end
end Conjectures.Erdos272
