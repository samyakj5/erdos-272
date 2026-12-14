module

public import Conjectures.Erdos272.DescentRankMoment
public import Conjectures.Erdos272.DescentToll

/-! A closed certificate for the rank-restricted grid sum on any board interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Rank
open RayErrors ShortBound

variable {n M N r u k K : ℕ}

def rate (N M K r : ℕ) : ℕ :=
  min (Descent.rate M r) (scale*(2*((K-1)/2))/N+1)

def toll (N M K : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => toll N M K r + 2*tally 55 2 (r+1) * rate N M K (r+1)

theorem toll_eq (N M K m : ℕ) :
    toll N M K m = ∑ r ∈ Icc 1 m, 2*tally 55 2 r * rate N M K r := by
  induction m with
  | zero => simp [toll]
  | succ m ih => rw [sum_Icc_succ_top (by omega),toll,ih]

theorem rate_bound (hp : 0 < N) (hl : N ≤ n) (hn : n ≤ M) (hk : k ≤ K) (r : ℕ) :
    scale * min ((n-1)/r-1) (2*((k-1)/2)) ≤ rate N M K r*n := by
  rw [rate,min_mul_of_nonneg _ _ (Nat.zero_le n)]
  apply le_min
  · exact (Nat.mul_le_mul_left _ (min_le_left ..)).trans (Descent.rate_bound hn r)
  have hh : 2*((k-1)/2) ≤ 2*((K-1)/2) := by omega
  refine (Nat.mul_le_mul_left _ ((min_le_right ..).trans hh)).trans ?_
  apply le_trans _ (Nat.mul_le_mul_left _ hl)
  rw [add_mul,one_mul]
  exact Nat.le_of_lt (Nat.lt_div_mul_add hp)

theorem toll_bound (hp : 0 < N) (hl : N ≤ n) (hn : n ≤ M) (hk : k ≤ K) :
    total n k * scale ≤ toll N M K M * n := by
  have hh := sum_le_sum_of_subset (f:=fun r : ℕ => r.primeFactors.card * cap n k r)
    (Icc_subset_Icc (le_refl 1) hn)
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [toll_eq,sum_mul,sum_mul]
  apply sum_le_sum
  intro r _
  have hv := tally_sound 55 (by decide : 2 ≤ 2) (by decide)
    (show Rough 2 r from fun _ h _ => h.two_le)
  have hw := Nat.mul_le_mul hv (rate_bound hp hl hn hk r)
  unfold cap
  linarith only [hw]

theorem budget (hp : 0 < N) (hl : N ≤ n) (hn : n ≤ M) (hk : k ≤ K)
    (ht : toll N M K M ≤ u*N) : total n k * unit ≤ u*n^2 := by
  have hg := ht.trans (Nat.mul_le_mul_left u hl)
  rw [sq,← mul_assoc]
  exact (toll_bound hp hl hn hk).trans (Nat.mul_le_mul_right n hg)

end PairRay.Rank
end
end Conjectures.Erdos272
