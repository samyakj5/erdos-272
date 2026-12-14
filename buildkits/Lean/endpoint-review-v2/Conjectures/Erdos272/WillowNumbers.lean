module

public import Conjectures.Erdos272.WillowTrim

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace Willow
open Oak
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q V A U t : ℕ} {S T : Block} {G : Family} {a : ℤ}

set_option maxRecDepth 150000
set_option maxHeartbeats 12000000


abbrev short0 (n h k : ℕ) : Prop :=
   37*n + flat k + 23*(n+(if k = 0 then 0 else n/3)+1) ≤ 3*(n-1-h).choose 2 + 23*(n+(n-1)/4)

abbrev shortHigh (n h E : ℕ) : Prop :=
  4000*(37*n + plus 10 + 23*E + 24*(16*n+h)) + 670*n^2 ≤
    4000*(4*(n-1-h).choose 2 + 24*(n+(n-1)/4))

abbrev prices (n : ℕ) : Prop :=
  short0 n (n/4) 10 ∧ short0 n ((n+1)/2) 4 ∧ short0 n (2*n/3) 1 ∧
  short0 n (3*n/4) 0 ∧ shortHigh n (880*n/10000) 1100 ∧ shortHigh n (1400*n/10000) 20

def checkPrices : ℕ → Bool
  | 0 => true
  | j+1 => decide (prices (369+j)) && checkPrices j

theorem checkedPrices : checkPrices 31 = true := by decide +kernel

theorem prices369 (hl : 369 ≤ n) (hu : n ≤ 399) : prices n := by
  have aux {j : ℕ} (hc : checkPrices j = true) (h : n < 369+j) : prices n := by
    induction j with
    | zero => omega
    | succ j ih =>
      simp only [checkPrices,Bool.and_eq_true] at hc
      by_cases he : n = 369+j
      · subst n; exact of_decide_eq_true hc.1
      exact ih hc.2 (by omega)
  exact aux checkedPrices (by omega)

theorem price_zero {k H : ℕ} (hn : 0 < n) (hu : U + t ≤ n+(if k = 0 then 0 else n/3)+1)
    (hR : R+(n-1-h).choose 2 ≤ (n-1).choose 2)
    (hw : 20*R+23*A ≤ 20*(n-1).choose 2 + 37*n + flat k)
    (hv : short0 n H k) (hh : h ≤ H) :
    t + A + R + U ≤ szabo n := by
  have hg := Nat.choose_le_choose 2 (show n-1-H ≤ n-1-h by omega)
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  unfold short0 at hv
  unfold szabo base
  omega

theorem limited_five {F : Family} {Y B : Block} {c u : ℤ} (w : Witness F n c B)
    (r : Second F c u Y) (hn : 369 ≤ n) (hu : n ≤ 399) (hh : 15 ≤ B.card)
    (ht : 10000*B.card ≤ 880*n) (hk : Y.card ≤ 5) : F.card ≤ szabo n := by
  have hr := w.regular369 hn hu
  have hw := trimmed w hn hu hh
  have hw' := Hazel.one23 (O:=(ordinary F).card) (c:=836) (v:=plus 10+23*1100)
    (by omega : n ≤ 1000) (by decide) hr (by rw [← Nat.add_assoc]; exact hw :
      20*(crooked (through F c)).card+23*(regular F).card+(ordinary F).card ≤
        20*(n-1).choose 2 + 37*n + (plus 10+23*1100))
  have hS := w.tiny_large (by omega)
  have hU := (r.small_away w (by omega)).trans (Nat.mul_le_mul_right n
    (show (Y.card-1)^2 ≤ 16 from Nat.pow_le_pow_left (show Y.card-1 ≤ 4 by omega) 2))
  have hx := PairRay.rooted w.good w.inside w.point w.misses
  have hd := w.divide
  have : B.card ≤ 880*n/10000 := by omega
  have hg := Nat.choose_le_choose 2 (show n-1-(880*n/10000) ≤ n-1-B.card by omega)
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have hv := (prices369 hn hu).2.2.2.2.1
  unfold shortHigh at hv
  unfold Hazel.Heavy23 at hw'
  unfold szabo base
  omega

theorem limited_upper {F : Family} {Y B : Block} {c u : ℤ} (w : Witness F n c B)
    (r : Second F c u Y) (hn : 369 ≤ n) (hu : n ≤ 399) (hh : 33 ≤ B.card)
    (ht : 10000*B.card ≤ 1400*n) (hk : Y.card ≤ 5) : F.card ≤ szabo n := by
  have hr := w.regular369 hn hu
  have hw := smallTrim w hn hu hh
  have hw' := Hazel.one23 (O:=(ordinary F).card) (c:=836) (v:=plus 10+23*20)
    (by omega : n ≤ 1000) (by decide) hr (by rw [← Nat.add_assoc]; exact hw :
      20*(crooked (through F c)).card+23*(regular F).card+(ordinary F).card ≤
        20*(n-1).choose 2 + 37*n + (plus 10+23*20))
  have hS := w.tiny_large (by omega)
  have hU := (r.small_away w (by omega)).trans (Nat.mul_le_mul_right n
    (show (Y.card-1)^2 ≤ 16 from Nat.pow_le_pow_left (show Y.card-1 ≤ 4 by omega) 2))
  have hx := PairRay.rooted w.good w.inside w.point w.misses
  have hd := w.divide
  have : B.card ≤ 1400*n/10000 := by omega
  have hg := Nat.choose_le_choose 2 (show n-1-(1400*n/10000) ≤ n-1-B.card by omega)
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have hv := (prices369 hn hu).2.2.2.2.2
  unfold shortHigh at hv
  unfold Hazel.Heavy23 at hw'
  unfold szabo base
  omega

theorem limited_low {F : Family} {Y B : Block} {c u : ℤ} (w : Witness F n c B)
    (r : Second F c u Y) (hn : 369 ≤ n) (hu : n ≤ 399) (hh : 15 ≤ B.card)
    (ht : 10000*B.card ≤ 1400*n) (hk : Y.card ≤ 5) : F.card ≤ szabo n := by
  by_cases h : 10000*B.card ≤ 880*n
  · exact limited_five w r hn hu hh h hk
  exact limited_upper w r hn hu (by omega) ht hk

end Willow
end
end Conjectures.Erdos272
