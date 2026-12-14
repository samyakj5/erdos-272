module

public import Conjectures.Erdos272.AcornBridge

/-! Bridge between the first and second avoider estimates on boards of size 632–689. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace WorstPoint
open Dominant ReserveGrid
variable {n : ℕ} {Y B : Block} {F : Family} {c u : ℤ}

set_option maxHeartbeats 8000000


set_option maxRecDepth 40000
set_option maxHeartbeats 20000000 in
theorem creditFive : acornReg 5 632 1652 58 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem creditFiveFine : savedWidth 5 632 86800 58 = true := by decide +kernel

theorem Second.little632 (w : Witness F n c B) (r : Second F c u Y)
    (hn : 632 ≤ n) (hu : n ≤ 689)
    (hr : 4000*(regular F).card + 1000*deficit n (ordinary F) ≤ 1664*n^2)
    (hs : 10000*B.card ≤ 649*n) (hlt : Y.card < B.card) (hy : Y.card < 5) :
    F.card ≤ szabo n := by
  have ht : 10000*(tiny F).card ≤ 649*n := by
    by_cases he : 2 < B.card
    · have := w.tiny_large he
      omega
    have := w.acorn_tiny (by omega) (by omega)
    omega
  have hv := (r.small_away w hlt).trans
    (Nat.mul_le_mul_right n (show (Y.card-1)^2 ≤ 9 from
      Nat.pow_le_pow_left (show Y.card-1 ≤ 3 by omega) 2))
  have hg := Dominant.half_gap (a := 9327) (b := 10000) (n := n) (h := B.card) (by omega)
  have hd := w.divide
  have hR := PairRay.rooted w.good w.inside w.point w.misses
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have hlo : 632*n ≤ n^2 := by simpa only [sq] using Nat.mul_le_mul_right n hn
  have hhi : n^2 ≤ 689*n := by simpa only [sq] using Nat.mul_le_mul_right n hu
  unfold szabo base
  omega

theorem Second.five632 (w : Witness F n c B) (r : Second F c u Y)
    (hn : 632 ≤ n) (hu : n ≤ 689)
    (hs : 10000*B.card ≤ 635*n) (hlt : Y.card < B.card) (hy : Y.card = 5) :
    F.card ≤ szabo n := by
  have hv₅ := r.regular_cap w (by decide : 2 ≤ (5:ℕ)) hy.ge (by omega)
  have hh := savedWidth_sound creditFiveFine hn (by omega)
  have hsq := sq_base n
  unfold base at hsq
  have ht' := r.hit_pair_tiny w (by omega) (by omega)
  have ht : 10000*(tiny F).card ≤ 635*n := by
    by_cases he : 2 < B.card
    · have := w.tiny_large he
      omega
    have := w.acorn_tiny (by omega) (by omega)
    omega
  have hv := (r.small_away w hlt).trans
    (Nat.mul_le_mul_right n (show (Y.card-1)^2 ≤ 16 from
      Nat.pow_le_pow_left (show Y.card-1 ≤ 4 by omega) 2))
  have hg := Dominant.half_gap (a := 9341) (b := 10000) (n := n) (h := B.card) (by omega)
  have hd := w.divide
  have hR := PairRay.rooted w.good w.inside w.point w.misses
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have hlo : 632*n ≤ n^2 := by simpa only [sq] using Nat.mul_le_mul_right n hn
  have hhi : n^2 ≤ 689*n := by simpa only [sq] using Nat.mul_le_mul_right n hu
  unfold szabo base at hh ⊢
  omega

theorem Second.fringe632 (w : Witness F n c B) (r : Second F c u Y) (hn : 632 ≤ n) (hu : n ≤ 689)
    (hk : Y.card ≤ B.card) (hy : 5 ≤ Y.card)
    (hs : 635*n < 10000*B.card) (hh : 10000*B.card ≤ 649*n) : F.card ≤ szabo n := by
  have hv₅ := r.regular_cap w (by decide : 2 ≤ (5:ℕ)) hy hk
  have hc := acornReg_sound creditFive hn (by omega)
  obtain ⟨a,l⟩ := w.data
  have ht := w.tiny_large (by omega)
  have weight (b s : ℕ) (hb : b*n ≤ 1000*B.card*s) (ht : s ≤ B.card-2) :
      b*n ≤ 1000*B.card*(B.card-2) := hb.trans (Nat.mul_le_mul_left _ ht)
  have hs' := PairRay.Descent.budget hn (by omega : n ≤ 739) toll632
  have hd := w.divide
  have hR := PairRay.rooted w.good w.inside w.point w.misses
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have hlo : 632*n ≤ n^2 := by simpa only [sq] using Nat.mul_le_mul_right n hn
  have hhi : n^2 ≤ 689*n := by simpa only [sq] using Nat.mul_le_mul_right n hu
  unfold szabo base
  by_cases h645 : 10000*B.card ≤ 645*n
  · have hv := tangent_lower l (by omega) w.two (k := 262) (by decide) hs'
      (weight 2476 39 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9331) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  have hv := tangent_lower l (by omega) w.two (k := 243) (by decide) hs'
    (weight 2515 39 (by omega) (by omega))
  have hg := Dominant.half_gap (a := 9327) (b := 10000) (n := n) (h := B.card) (by omega)
  omega

theorem Witness.middle632 (w : Witness F n c B) (hn : 632 ≤ n) (hu : n ≤ 689)
    (hr : 4000*(regular F).card + 1000*deficit n (ordinary F) ≤ 1664*n^2)
    (hs : 649*n < 10000*B.card) (hh : 25*B.card ≤ 2*n) : F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := w.data
  have ht := w.tiny_large (by omega)
  have weight (b s : ℕ) (hb : b*n ≤ 1000*B.card*s) (ht : s ≤ B.card-2) :
      b*n ≤ 1000*B.card*(B.card-2) := hb.trans (Nat.mul_le_mul_left _ ht)
  have hs' := PairRay.Descent.budget hn (by omega : n ≤ 739) toll632
  have hd := w.divide
  have hR := PairRay.rooted w.good w.inside w.point w.misses
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have hlo : 632*n ≤ n^2 := by simpa only [sq] using Nat.mul_le_mul_right n hn
  have hhi : n^2 ≤ 689*n := by simpa only [sq] using Nat.mul_le_mul_right n hu
  unfold szabo base
  by_cases h683 : 10000*B.card ≤ 683*n
  · have hv := tangent_lower l (by omega) w.two (k := 202) (by decide) hs'
      (weight 2596 40 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9293) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h769 : 10000*B.card ≤ 769*n
  · have hv := tangent_lower l (by omega) w.two (k := 66) (by decide) hs'
      (weight 2868 42 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9207) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h796 : 10000*B.card ≤ 796*n
  · have hv := tangent_lower l (by omega) w.two (k := 0) (by decide) hs'
      (weight 3614 47 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9180) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  have hv := tangent_lower l (by omega) w.two (k := 0) (by decide) hs'
    (weight 3900 49 (by omega) (by omega))
  have hg := Dominant.half_gap (a := 9176) (b := 10000) (n := n) (h := B.card) (by omega)
  omega

end WorstPoint
end
end Conjectures.Erdos272

