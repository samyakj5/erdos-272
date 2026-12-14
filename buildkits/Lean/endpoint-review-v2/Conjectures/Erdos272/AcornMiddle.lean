module

public import Conjectures.Erdos272.AcornBridge

/-! Bridge between the first and second avoider estimates on boards of size 690–739. -/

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

set_option maxHeartbeats 2800000

theorem Second.little690 (w : Witness F n c B) (r : Second F c u Y)
    (hn : 690 ≤ n) (hu : n ≤ 739)
    (hr : 4000*(regular F).card + 1000*deficit n (ordinary F) ≤ 1664*n^2)
    (hs : 10000*B.card ≤ 609*n) (hlt : Y.card < B.card) (hy : Y.card < 6) :
    F.card ≤ szabo n := by
  have ht : 10000*(tiny F).card ≤ 609*n := by
    by_cases he : 2 < B.card
    · have := w.tiny_large he
      omega
    have := w.acorn_tiny (by omega) (by omega)
    omega
  have hv := (r.small_away w hlt).trans
    (Nat.mul_le_mul_right n (show (Y.card-1)^2 ≤ 16 from
      Nat.pow_le_pow_left (show Y.card-1 ≤ 4 by omega) 2))
  have hg := Dominant.half_gap (a := 9369) (b := 10000) (n := n) (h := B.card) (by omega)
  have hd := w.divide
  have hR := PairRay.rooted w.good w.inside w.point w.misses
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have hlo : 690*n ≤ n^2 := by simpa only [sq] using Nat.mul_le_mul_right n hn
  have hhi : n^2 ≤ 739*n := by simpa only [sq] using Nat.mul_le_mul_right n hu
  unfold szabo base
  omega

theorem Second.fringe690 (w : Witness F n c B) (r : Second F c u Y)
    (hn : 690 ≤ n) (hu : n ≤ 739) (hk : Y.card ≤ B.card) (hy : 6 ≤ Y.card)
    (hs : 600*n < 10000*B.card) (hh : 10000*B.card ≤ 609*n) :
    F.card ≤ szabo n := by
  have hr := r.regular_cap w (by decide : 2 ≤ (6:ℕ)) hy hk
  have hc := acornReg_sound credit690 hn (by omega)
  obtain ⟨a,l⟩ := w.data
  have ht := w.tiny_large (by omega)
  have hs' := PairRay.Descent.budget hn hu toll690
  have hb : 2400*n ≤ 1000*B.card*(B.card-2) :=
    le_trans (b:=1000*B.card*40) (by omega) (Nat.mul_le_mul_left _ (by omega))
  have hv := tangent_lower l (by omega) w.two (k := 300) (by decide) hs' hb
  have hg := Dominant.half_gap (a := 9369) (b := 10000) (n := n) (h := B.card) (by omega)
  have hd := w.divide
  have hR := PairRay.rooted w.good w.inside w.point w.misses
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have hlo : 690*n ≤ n^2 := by simpa only [sq] using Nat.mul_le_mul_right n hn
  have hhi : n^2 ≤ 739*n := by simpa only [sq] using Nat.mul_le_mul_right n hu
  unfold szabo base
  omega

theorem Witness.middle690 (w : Witness F n c B) (hn : 690 ≤ n) (hu : n ≤ 739)
    (hr : 4000*(regular F).card + 1000*deficit n (ordinary F) ≤ 1664*n^2)
    (hs : 609*n < 10000*B.card) (hh : 25*B.card ≤ 2*n) : F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := w.data
  have ht := w.tiny_large (by omega)
  have weight (b s : ℕ) (hb : b*n ≤ 1000*B.card*s) (ht : s ≤ B.card-2) :
      b*n ≤ 1000*B.card*(B.card-2) := hb.trans (Nat.mul_le_mul_left _ ht)
  have hs' := PairRay.Descent.budget hn hu toll690
  have hd := w.divide
  have hR := PairRay.rooted w.good w.inside w.point w.misses
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have hlo : 690*n ≤ n^2 := by simpa only [sq] using Nat.mul_le_mul_right n hn
  have hhi : n^2 ≤ 739*n := by simpa only [sq] using Nat.mul_le_mul_right n hu
  unfold szabo base
  by_cases h624 : 10000*B.card ≤ 624*n
  · have hv := tangent_lower l (by omega) w.two (k := 252) (by decide) hs'
      (weight 2496 41 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9354) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h691 : 10000*B.card ≤ 691*n
  · have hv := tangent_lower l (by omega) w.two (k := 190) (by decide) hs'
      (weight 2620 42 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9287) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h781 : 10000*B.card ≤ 781*n
  · have hv := tangent_lower l (by omega) w.two (k := 0) (by decide) hs'
      (weight 3178 46 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9197) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h797 : 10000*B.card ≤ 797*n
  · have hv := tangent_lower l (by omega) w.two (k := 0) (by decide) hs'
      (weight 4061 52 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9181) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  have hv := tangent_lower l (by omega) w.two (k := 0) (by decide) hs'
    (weight 4224 53 (by omega) (by omega))
  have hg := Dominant.half_gap (a := 9178) (b := 10000) (n := n) (h := B.card) (by omega)
  omega

end WorstPoint
end
end Conjectures.Erdos272

