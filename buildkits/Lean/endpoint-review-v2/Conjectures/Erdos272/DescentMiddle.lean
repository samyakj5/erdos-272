module

public import Conjectures.Erdos272.DescentTangent
public import Conjectures.Erdos272.DominantNumbers
public import Conjectures.Erdos272.PairRayRooted

/-! The upper portion of the intermediate height range from 1,000. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace WorstPoint
open ShortBound Holes

variable {n : ℕ} {F : Family} {c : ℤ} {B : Block}

/-- Counting exposed triples at height at least 4.9% of the board. -/
theorem Witness.middle1000 (w : Witness F n c B) (hn : 1000 ≤ n)
    (hr : 4000*(regular F).card + 1000*deficit n (ordinary F) ≤ 1664*n^2)
    (hs : 49*n < 1000*B.card) (hh : 25*B.card ≤ 2*n) : F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := w.data
  have hd := w.divide
  have ht := w.tiny_large (by omega)
  have hR := PairRay.rooted w.good w.inside w.point w.misses
  have h2 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at h2
  change n.choose 2 = n-1+(n-1).choose 2 at h2
  have weight (b s : ℕ) (hb : b*n ≤ 1000*B.card*s) (ht : s ≤ B.card-2) :
      b*n ≤ 1000*B.card*(B.card-2) := hb.trans (Nat.mul_le_mul_left _ ht)
  unfold szabo base
  by_cases h50 : 1000*B.card ≤ 50*n
  · have hv := tangent1000 l hn w.two (k := 324) (by decide)
      (weight 2352 48 (by omega) (by omega))
    have hg := Dominant.gap (a := 948) (b := 1000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h55 : 1000*B.card ≤ 55*n
  · have hv := tangent1000 l hn w.two (k := 275) (by decide)
      (weight 2450 49 (by omega) (by omega))
    have hg := Dominant.gap (a := 943) (b := 1000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h65 : 1000*B.card ≤ 65*n
  · have hv := tangent1000 l hn w.two (k := 15) (by decide)
      (weight 2970 54 (by omega) (by omega))
    have hg := Dominant.gap (a := 933) (b := 1000) (n := n) (h := B.card) (by omega)
    omega
  by_cases h70 : 1000*B.card ≤ 70*n
  · have hv := tangent1000 l hn w.two (k := 0) (by decide)
      (weight 4160 64 (by omega) (by omega))
    have hg := Dominant.gap (a := 928) (b := 1000) (n := n) (h := B.card) (by omega)
    omega
  have hv := tangent1000 l hn w.two (k := 0) (by decide)
    (weight 4830 69 (by omega) (by omega))
  have hg := Dominant.gap (a := 918) (b := 1000) (n := n) (h := B.card) (by omega)
  omega

end WorstPoint
end
end Conjectures.Erdos272
