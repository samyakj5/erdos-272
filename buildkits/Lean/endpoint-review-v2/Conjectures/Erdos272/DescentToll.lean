module

public import Conjectures.Erdos272.DescentMoment
public import Conjectures.Erdos272.RayErrorsHarmonic

/-! A closed certificate for the directional grid sum on any board interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Descent
open RayErrors ShortBound

variable {n M N r u : ℕ}

def rate (M r : ℕ) : ℕ :=
  let Q := (M-1)/r
  if Q ≤ 1 then 0 else scale*(Q-1)/(Q*r+1)+1

def toll (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => toll M r + 2*tally 55 2 (r+1) * rate M (r+1)

theorem toll_eq (M m : ℕ) : toll M m = ∑ r ∈ Icc 1 m, 2*tally 55 2 r * rate M r := by
  induction m with
  | zero => simp [toll]
  | succ m ih => rw [sum_Icc_succ_top (by omega),toll,ih]

theorem rate_bound (hn : n ≤ M) (r : ℕ) :
    scale*((n-1)/r-1) ≤ rate M r*n := by
  let q := (n-1)/r
  let Q := (M-1)/r
  have hle : q ≤ Q := Nat.div_le_div_right (Nat.sub_le_sub_right hn 1)
  change scale*(q-1) ≤ _
  by_cases h : q ≤ 1
  · simp [Nat.sub_eq_zero_of_le h]
  have hq : q*r+1 ≤ n := by
    have hp : 1 ≤ n := by
      by_contra! he
      have : n=0 := by omega
      simp [q,this] at h
    have ht : q*r ≤ n-1 := Nat.div_mul_le_self _ _
    omega
  have hQ : ¬ Q ≤ 1 := by omega
  have hp : (q-1)*(Q*r+1) ≤ (Q-1)*(q*r+1) := by
    zify [show 1 ≤ q by omega,show 1 ≤ Q by omega] at hle ⊢
    nlinarith only [hle,mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg r)]
  have hc : scale*(Q-1) ≤ rate M r*(Q*r+1) := by
    change scale*(Q-1) ≤ (if Q ≤ 1 then 0 else scale*(Q-1)/(Q*r+1)+1)*(Q*r+1)
    rw [ite_eq_right hQ,add_mul,one_mul]
    exact Nat.le_of_lt (Nat.lt_div_mul_add (by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Q*r+1 by omega)
  have ha := Nat.mul_le_mul_right n hc
  have hb := Nat.mul_le_mul_left scale (hp.trans (Nat.mul_le_mul_left (Q-1) hq))
  linarith only [ha,hb]

theorem toll_bound (hn : n ≤ M) :
    total n * scale ≤ toll M M * n := by
  have hh := sum_le_sum_of_subset (f:=fun r : ℕ => r.primeFactors.card*(2*((n-1)/r-1)))
    (Icc_subset_Icc (le_refl 1) hn)
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [toll_eq,sum_mul,sum_mul]
  apply sum_le_sum
  intro r _
  have hv := tally_sound 55 (by decide : 2 ≤ 2) (by decide)
    (show Rough 2 r from fun _ h _ => h.two_le)
  have hw := Nat.mul_le_mul hv (rate_bound hn r)
  linarith only [hw]

theorem budget (hl : N ≤ n) (hn : n ≤ M) (ht : toll M M ≤ u*N) :
    total n * unit ≤ u*n^2 := by
  have hg := ht.trans (Nat.mul_le_mul_left u hl)
  rw [sq,← mul_assoc]
  exact (toll_bound hn).trans (Nat.mul_le_mul_right n hg)

end PairRay.Descent
end
end Conjectures.Erdos272
