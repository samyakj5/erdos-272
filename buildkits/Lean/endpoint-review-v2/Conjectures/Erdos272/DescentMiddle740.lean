module

public import Conjectures.Erdos272.DescentLimit740
public import Conjectures.Erdos272.PairRayRooted

/-! Intermediate witnesses below one thousand points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint
open ShortBound Holes
variable {n : ℕ} {F : Family} {c : ℤ} {B : Block}

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem Witness.middle740 (w : Witness F n c B) (hn : 740 ≤ n) (hu : n ≤ 999)
    (hr : 4000*(regular F).card + 1000*deficit n (ordinary F) ≤ 1664*n^2)
    (hs : 582*n < 10000*B.card) (hh : 25*B.card ≤ 2*n) : F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := w.data
  have hd := w.divide
  have ht := w.tiny_large (by omega)
  have hR := PairRay.rooted w.good w.inside w.point w.misses
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have weight (b s : ℕ) (hb : b*n ≤ 1000*B.card*s) (ht : s ≤ B.card-2) :
      b*n ≤ 1000*B.card*(B.card-2) := hb.trans (Nat.mul_le_mul_left _ ht)
  have hs' := PairRay.Descent.budget hn hu (by decide +kernel : PairRay.Descent.toll 999 999 ≤ 22038*740)
  unfold szabo base
  by_cases h589 : 10000*B.card ≤ 589*n
  · have hv := tangent_lower l (by omega) w.two (k := 278) (by decide) hs'
      (weight 2444 42 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9390) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h608 : 10000*B.card ≤ 608*n
  · have hv := tangent_lower l (by omega) w.two (k := 264) (by decide) hs'
      (weight 2473 42 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9371) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h688 : 10000*B.card ≤ 688*n
  · have hv := tangent_lower l (by omega) w.two (k := 193) (by decide) hs'
      (weight 2614 43 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9291) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h786 : 10000*B.card ≤ 786*n
  · have hv := tangent_lower l (by omega) w.two (k := 0) (by decide) hs'
      (weight 3371 49 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9193) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  have hv := tangent_lower l (by omega) w.two (k := 0) (by decide) hs'
    (weight 4480 57 (by omega) (by omega))
  have hg := Dominant.half_gap (a := 9179) (b := 10000) (n := n) (h := B.card) (by omega)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem Witness.middle800 (w : Witness F n c B) (hn : 800 ≤ n) (hu : n ≤ 999)
    (hr : 4000*(regular F).card + 1000*deficit n (ordinary F) ≤ 1664*n^2)
    (hs : 556*n < 10000*B.card) (hh : 25*B.card ≤ 2*n) : F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := w.data
  have hd := w.divide
  have ht := w.tiny_large (by omega)
  have hR := PairRay.rooted w.good w.inside w.point w.misses
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have weight (b s : ℕ) (hb : b*n ≤ 1000*B.card*s) (ht : s ≤ B.card-2) :
      b*n ≤ 1000*B.card*(B.card-2) := hb.trans (Nat.mul_le_mul_left _ ht)
  have hs' := PairRay.Descent.budget hn hu (by decide +kernel : PairRay.Descent.toll 999 999 ≤ 20385*800)
  unfold szabo base
  by_cases h557 : 10000*B.card ≤ 557*n
  · have hv := tangent_lower l (by omega) w.two (k := 305) (by decide) hs'
      (weight 2390 43 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9424) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h561 : 10000*B.card ≤ 561*n
  · have hv := tangent_lower l (by omega) w.two (k := 303) (by decide) hs'
      (weight 2395 43 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9420) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h574 : 10000*B.card ≤ 574*n
  · have hv := tangent_lower l (by omega) w.two (k := 294) (by decide) hs'
      (weight 2412 43 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9407) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h650 : 10000*B.card ≤ 650*n
  · have hv := tangent_lower l (by omega) w.two (k := 238) (by decide) hs'
      (weight 2525 44 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9331) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h792 : 10000*B.card ≤ 792*n
  · have hv := tangent_lower l (by omega) w.two (k := 0) (by decide) hs'
      (weight 3315 51 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9189) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  have hv := tangent_lower l (by omega) w.two (k := 0) (by decide) hs'
    (weight 4910 62 (by omega) (by omega))
  have hg := Dominant.half_gap (a := 9181) (b := 10000) (n := n) (h := B.card) (by omega)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem Witness.middle900 (w : Witness F n c B) (hn : 900 ≤ n) (hu : n ≤ 999)
    (hr : 4000*(regular F).card + 1000*deficit n (ordinary F) ≤ 1664*n^2)
    (hs : 519*n < 10000*B.card) (hh : 25*B.card ≤ 2*n) : F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := w.data
  have hd := w.divide
  have ht := w.tiny_large (by omega)
  have hR := PairRay.rooted w.good w.inside w.point w.misses
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have weight (b s : ℕ) (hb : b*n ≤ 1000*B.card*s) (ht : s ≤ B.card-2) :
      b*n ≤ 1000*B.card*(B.card-2) := hb.trans (Nat.mul_le_mul_left _ ht)
  have hs' := PairRay.Descent.budget hn hu (by decide +kernel : PairRay.Descent.toll 999 999 ≤ 18120*900)
  unfold szabo base
  by_cases h522 : 10000*B.card ≤ 522*n
  · have hv := tangent_lower l (by omega) w.two (k := 333) (by decide) hs'
      (weight 2335 45 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9461) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h534 : 10000*B.card ≤ 534*n
  · have hv := tangent_lower l (by omega) w.two (k := 326) (by decide) hs'
      (weight 2349 45 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9449) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h652 : 10000*B.card ≤ 652*n
  · have hv := tangent_lower l (by omega) w.two (k := 246) (by decide) hs'
      (weight 2509 47 (by omega) (by omega))
    have hg := Dominant.half_gap (a := 9331) (b := 10000) (n := n) (h := B.card) (by omega)
    omega
  have hv := tangent_lower l (by omega) w.two (k := 0) (by decide) hs'
    (weight 3716 57 (by omega) (by omega))
  have hg := Dominant.half_gap (a := 9183) (b := 10000) (n := n) (h := B.card) (by omega)
  omega

end WorstPoint
end
end Conjectures.Erdos272
