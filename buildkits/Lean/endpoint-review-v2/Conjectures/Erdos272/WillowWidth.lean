module

public import Conjectures.Erdos272.WillowGrid

/-! Use the actual point that every short interval must contain. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace WorstPoint

variable {x y z a c u : ℤ} {d e k L M r v w n j i m : ℕ} {S T B Y : Block} {F G : Family}

def cutStep (n k H L T d : ℕ) :=
  let count := capacity k ((n-1)/d)
  if n ≤ (H-1)*d then min count (orbitBound k (L/d) (T/d)) else count

def cutSum (n k H L T : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => cutSum n k H L T j + cutStep n k H L T (j+2)

theorem cut_eq (n k H L T j : ℕ) :
    cutSum n k H L T (j-1) = ∑ d ∈ Icc 2 j, cutStep n k H L T d := by
  induction j with
  | zero => simp [cutSum]
  | succ j ih =>
    by_cases h : j = 0
    · subst j
      simp [cutSum]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [Nat.succ_sub_one,cutSum,sum_Icc_succ_top (by omega)]
    rw [Nat.succ_sub_one] at ih
    rw [ih]

def orbitCap (n k H L T : ℕ) :=
  (n+1)^2+4*k.choose 3 + cutSum n k H L T ((n-1)/(k-1)-1)

theorem Second.orbit_cap {T' : ℕ} (w : Witness F n c B) (r : Second F c u Y)
    (ht : 2 ≤ k) (hh : k ≤ Y.card) (hk : Y.card ≤ B.card)
    (hl : (c-1).toNat ≤ L) (hr : ((n:ℤ)-c).toNat ≤ T') :
    4*(regular F).card + Holes.deficit n (ordinary F) ≤ orbitCap n k B.card L T' := by
  obtain ⟨a,ha⟩ := w.data
  have hc := ha.atlas.eq
  have hs := regular_split w ht
  have hv := r.short_regular w hh hk
  have aux (d : ℕ) (hd : d ∈ Icc 2 ((n-1)/(k-1))) :
      4*(longProgressions F k d).card ≤ cutStep n k B.card L T' d := by
    have hd' : 0 < d := by have := (mem_Icc.mp hd).1; omega
    have hv' := step_capacity w ht hd'
    simp only [cutStep]
    split
    next hf =>
      exact le_min hv' (center_step w ht hd' hf (Nat.div_le_div_right hl) (Nat.div_le_div_right hr))
    exact hv'
  have hv' := sum_le_sum aux
  rw [← mul_sum,← cut_eq] at hv'
  unfold orbitCap
  omega

def orbitCheck (v n p H W : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 =>
      decide (4*p*n^2 + 1000000*orbitCap n v H (W*(j+1)-1) (n-1-W*j) + 4000000*(1+(n-1).choose 2) ≤
        4000000*szabo n + 4000000*(n-1-H).choose 2) && orbitCheck v n p H W j

theorem orbitCheck_sound {v p W j : ℕ} (w : Witness F n c B) (r : Second F c u Y)
    (ht : 2 ≤ v) (hh : v ≤ Y.card) (hk : Y.card ≤ B.card)
    (htest : orbitCheck v n p B.card W j = true) (hc : (c-1).toNat < W*j) :
    4*p*n^2 + 1000000*(4*(regular F).card + Holes.deficit n (ordinary F)) +
      4000000*(1+(n-1).choose 2) ≤
      4000000*szabo n + 4000000*(n-1-B.card).choose 2 := by
  induction j with
  | zero => simp at hc
  | succ j ih =>
    simp only [orbitCheck,Bool.and_eq_true] at htest
    by_cases h : (c-1).toNat < W*j
    · exact ih htest.2 h
    have hv := of_decide_eq_true htest.1
    have hpt := mem_board.mp w.point
    have hu := r.orbit_cap w ht hh hk (by omega : (c-1).toNat ≤ W*(j+1)-1)
      (by omega : ((n:ℤ)-c).toNat ≤ n-1-W*j)
    omega

end WorstPoint
end
end Conjectures.Erdos272
