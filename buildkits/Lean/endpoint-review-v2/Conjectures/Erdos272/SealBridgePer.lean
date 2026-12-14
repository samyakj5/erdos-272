module

public import Conjectures.Erdos272.SealBridgeRoll
public import Conjectures.Erdos272.FuseMonotone

/-! Upper bounds obtained by choosing a single price per column. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.SealBridgeCode
open Spark
variable {n N M k H s d j u Δ lo hi L C P Q v t r g w X Y b q A B a code : ℕ}


variable {pr : ℕ × ℕ}

theorem secondary :
    (payStep N M k H s Δ d lo hi u pr).2 ≤ (payStep N M k H s Δ d lo hi u pr).1 := by
  simp only [payStep, Spark.choose, low_eq]
  split
  · exact le_rfl
  exact Nat.min_le_left _ _

theorem direct :
    (payStep N M k H s Δ d lo hi u pr).1 ≤ per N k H s Δ M d lo hi u pr.1 := by
  simp only [payStep, Spark.choose, low_eq]
  split
  · exact le_rfl
  exact min_le_left _ _

theorem column_cap (hv : rateV k s d M Δ lo ≤ 14) (hp : pr.2 ≤ P) :
    (payStep N M k H s Δ d lo hi u pr).2 ≤ P + column N M k s Δ d lo hi u (rateV k s d M Δ lo) := by
  simp only [payStep, Spark.choose, Nat.blt_eq, low_eq, ite_eq_right (not_lt.mpr hv)]
  exact (min_le_right _ _).trans (Nat.add_le_add_right hp _)

theorem joined (hv : rateV k s d M Δ lo ≤ 14) :
    (payStep N M k H s Δ d lo hi u pr).1 ≤
      together N M k H s Δ d lo hi u (rateV k s d M Δ lo) (pr.2+column N M k s Δ d lo hi u (rateV k s d M Δ lo)) := by
  simp only [payStep, Spark.choose, Nat.blt_eq, low_eq, ite_eq_right (not_lt.mpr hv)]
  exact min_le_right _ _

theorem local_basic :
    (payStep N M k H s Δ d lo hi u pr).1 ≤ pr.1+basic N u k H s Δ M d lo hi := by
  refine direct.trans ?_
  simp only [per, Spark.choose, low_eq]
  split <;> split
  · exact (Nat.min_le_left ..).trans (Nat.min_le_left ..)
  · exact Nat.min_le_left ..
  · exact Nat.min_le_left ..
  exact le_rfl

theorem local_pay (hp : pr.1 ≤ P) :
    (payStep N M k H s Δ d lo hi u pr).1 ≤ P+
      pay k s (label N u k s Δ M d lo hi 0) (fee N k s H d (high (rateV k s d M Δ lo) 1)) := by
  refine local_basic.trans (Nat.add_le_add hp ?_)
  simp only [basic, Spark.choose, low_eq]
  split
  · exact le_rfl
  exact min_le_left _ _

theorem local_arc (he : ok N u s d = true) (hp : pr.1 ≤ P) (hq : s ≤ 2 → pr.1=P) :
    (payStep N M k H s Δ d lo hi u pr).1 ≤
      arc k s (fee N k s H d (high (rateV k s d M Δ lo) 1)) (hue N ((s+1)*d) Δ lo hi u) P (disc N k s d lo) := by
  refine direct.trans ?_
  let g := fee N k s H d (high (rateV k s d M Δ lo) 1)
  have hm : arc k s g (hue N ((s+1)*d) Δ lo hi u) pr.1 (disc N k s d lo) ≤ arc k s g (hue N ((s+1)*d) Δ lo hi u) P (disc N k s d lo) := by
    by_cases h : s ≤ 2
    · rw [hq h]
    rw [arc_eq, arc_eq]
    exact Fuse.arc_mono (by omega) hp
  refine le_trans ?_ hm
  simp only [per, Spark.choose, ite_eq_left he, low_eq]
  split
  · exact (min_le_left _ _).trans (min_le_right _ _)
  exact min_le_right _ _

theorem local_safe (he : safe N M k s d hi u = true) (hp : pr.1 ≤ P) :
    (payStep N M k H s Δ d lo hi u pr).1 ≤
      P+hue N ((s+1)*d) Δ lo hi u+(2*s+2*d+hi*M/unit)*fee N k s H d (high (rateV k s d M Δ lo) 1) := by
  refine direct.trans ?_
  simp only [per, Spark.choose, ite_eq_left he, low_eq]
  exact (min_le_right _ _).trans (Nat.add_le_add_right (Nat.add_le_add_right hp _) _)

end ShortBound.SealBridgeCode
end
end Conjectures.Erdos272

