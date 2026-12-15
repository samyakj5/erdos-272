module

public import LeanNext.ADDoubleFive

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular
and Lemma lem:pairs-graph. The two savings furnished by long
ordinary intervals apply at every cutoff from four to the minimum
avoider size. Retain the actual short counts for subsequent tests. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADGenericFive
open Finset WorstPoint CoverGraph ADDoubleFive
open scoped BigOperators Classical
noncomputable section

variable {n t : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

theorem charge (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 80 ≤ n) (hu : n ≤ 93) (hm : 5 ≤ W.card) (hs : W.card ≤ 10)
    (ht : 4 ≤ t) (top : t ≤ W.card) :
    (avoidRows F c).card + (crooked (through F c)).card + (n-1-W.card).choose 2 +
      (regular F).card + (smallProgressions F 4).card + (2*n-59) ≤
      4*(n-4)-4 + (n-1).choose 2 + min W.card (smallProgressions F 4).card +
      (smallProgressions F t).card + ADNine.longCost n t := by
  let D := (smallProgressions F t).card + ADNine.longCost n t - (regular F).card
  have reg := ADNine.long_bound (k := t) w (by omega)
  have paid : (regular F).card + D ≤
      (smallProgressions F t).card + ADNine.longCost n t := by
    unfold D
    omega
  by_cases enough : 2*n-59 ≤ D
  · have := ADNine.matching w r hk hm (by omega)
    have := (CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w hm) (by omega)).1
    have := PairRay.rooted w.good w.inside w.point w.misses
    omega
  obtain ⟨cap,small,lack⟩ := rounded D (mem_range.mpr (by omega))
  have rich : Rich F n (cutoff D) := by
    intro X hx size
    by_contra miss
    have claim := ADLongGap.holes (k := t) w (by omega) (by omega) (cutoff D)
      (by omega) X hx size (by
        intro I hi len
        have long : ADDoubleFive.Long F n (cutoff D) I :=
          ⟨mem_filter.mpr ⟨(mem_filter.mp hi).1,by omega⟩,len⟩
        exact disjoint_left.mpr fun z hz hz' => miss ⟨I,long,z,hz',hz⟩)
    have low : (cutoff D+1).choose 2 - (cutoff D-3+1).choose 2 ≤ D := by
      change _ ≤ (smallProgressions F t).card + ADNine.longCost n t - (regular F).card
      omega
    exact lack.not_ge low
  have := ADDoubleFive.double w r hk hn hu hm hs rich
  omega

end
end Conjectures.Erdos272.Middle.ADGenericFive
