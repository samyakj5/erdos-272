module

public import LeanNext.ADLowCharge
public import LeanNext.ADBlock
public import LeanNext.UnequalCentre
public import LeanNext.MiddleBridge

/-! paper/tex/pairs.tex, Propositions prop:pairs-equal and prop:pairs-long.
For second minimum three the 22:20 reservation bound works up to
two fifths of the board. Above that point apply it only in the first
graph alternative. This leaves four endpoint comparisons per board. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowConclusion
open Finset WorstPoint CoverGraph ReserveGrid StarNegative
open scoped BigOperators Classical
noncomputable section

variable {n m h U T D : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

def test (n m U T D : ℕ) : Bool :=
  let j := n-1-m
  decide (71*(n-1) + 88*(U+T) + 6180*D <
    88*(n+(n-1)/4) + 4*(j*(j-1)))

def casesAt (n : ℕ) : Bool :=
  test n (1+(n-1)/7) (4*(n-4)-4) (3*n) 6 &&
    test n (1+(n-1)/3) (4*(n-4)-4) 0 6 &&
    test n ((2*n-1)/5) (4*(n-4)-4) 0 2 &&
    test n (1+n/2) (2*(n-4)) 0 2

set_option maxRecDepth 4000 in
theorem forty : ∀ i ∈ range 40, casesAt (260+i) = true := by decide +kernel

theorem checked (hn : 260 ≤ n) (hu : n ≤ 299) :
    test n (1+(n-1)/7) (4*(n-4)-4) (3*n) 6 = true ∧
    test n (1+(n-1)/3) (4*(n-4)-4) 0 6 = true ∧
    test n ((2*n-1)/5) (4*(n-4)-4) 0 2 = true ∧
    test n (1+n/2) (2*(n-4)) 0 2 = true := by
  have h := forty (n-260) (mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hn] at h
  simpa only [casesAt,Bool.and_eq_true,and_assoc] using h

theorem quote (ok : test n m U T D = true) (limit : h ≤ m) :
    2*(∑ i ∈ Icc 1 n, OpeningPure.rate n i) + 22*(U+T) + 1545*D <
      22*(n+(n-1)/4) + 2*(n-1-h).choose 2 := by
  unfold test at ok
  have cost := of_decide_eq_true ok
  have eq := StarNegative.twice_eq (n-1-m)
  unfold StarNegative.twice at eq
  have le := Nat.choose_le_choose 2 (Nat.sub_le_sub_left limit (n-1))
  have rate := OpeningPure.rate_total n
  omega

theorem active_six (F : Family) (c : ℤ) : (StarEarly.active F c).card ≤ 6 := by
  have sub : StarEarly.active F c ⊆ Icc 1 6 := filter_subset ..
  exact (card_le_card sub).trans (by decide)

theorem active_two (w : Witness F n c W) (large : 1+(n-1)/3 < W.card) :
    (StarEarly.active F c).card ≤ 2 := by
  have sub : StarEarly.active F c ⊆ Icc 1 2 := by
    intro d hd
    obtain ⟨hr,_,hpos⟩ := mem_filter.mp hd
    refine mem_Icc.mpr ⟨(mem_Icc.mp hr).1,?_⟩
    obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (visitors F c d).card from hpos)
    obtain ⟨ht,hn⟩ := mem_avoids.mp hs
    have hf := step_sub Subset.rfl d ht
    have size := w.lower S (mem_avoids.mpr ⟨hf,hn⟩)
    have span := ((byStep_line (F := F) Subset.rfl ht).bounds (w.inside hf)).2.2
    by_contra! bad
    have := Nat.mul_le_mul (show W.card-1 ≤ S.card-1 by omega) bad
    omega
  exact (card_le_card sub).trans (by decide)

theorem paid (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299) (high : 4+(n-92)/12 < W.card)
    (limit : W.card ≤ m) (graph : (avoidRows F c).card ≤ U)
    (tail : (if W.card ≤ 1+(n-1)/7 then 3*n else 0) ≤ T)
    (grids : (StarEarly.active F c).card ≤ D) (ok : test n m U T D = true) :
    F.card ≤ szabo n := by
  obtain ⟨B,ho,hq,reserve⟩ := ADBlock.reserve_outside w hn hu high
  have cost := ADLowCharge.selected w hr (by omega) hu ho hq
  have sum := ADBlock.tail w hn hu high
  have split := StarEarly.split_early F c
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have rows := UnequalHigh.partition w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  have price := quote ok limit
  unfold source at cost
  unfold szabo
  omega

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299) (high : 4+(n-92)/12 < W.card) :
    F.card ≤ szabo n := by
  obtain ⟨one,two,three,four⟩ := checked hn hu
  have graph := (CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w (by omega))
    (by omega)).1
  by_cases short : W.card ≤ 1+(n-1)/7
  · exact paid w hr r hk hn hu high short graph (by rw [ite_eq_left short]) (active_six F c) one
  have zero : (if W.card ≤ 1+(n-1)/7 then 3*n else 0) ≤ 0 := by rw [ite_eq_right short]
  by_cases middle : W.card ≤ 1+(n-1)/3
  · exact paid w hr r hk hn hu high middle graph zero (active_six F c) two
  have few := active_two w (by omega)
  by_cases tall : 2*n ≤ 5*W.card
  · by_cases many : UnequalHigh.lowBound n < (avoidRows F c).card
    · exact UnequalGap.large_graph w r hk (by omega) hu tall many
    by_contra! big
    exact big.not_ge (paid w hr r hk hn hu high (HeightConclusion.height w big)
      (le_of_not_gt many) zero few four)
  exact paid w hr r hk hn hu high (show W.card ≤ (2*n-1)/5 by omega) graph zero few three

/-- Proposition prop:pairs-long including both orientations. -/
theorem unequal (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < W.card) (hn : 260 ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n := by
  by_cases low : W.card ≤ 4+(n-92)/12
  · exact UnequalEnd.unequal_three w r hk high low (by omega) hu
  have hm : 4+(n-92)/12 < W.card := by omega
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm
  have h' := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm)
  rwa [reflect_card] at h'

/-- Every height, with no exclusion on the two marked points. -/
theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  obtain ⟨S,hs,hmiss,hcard⟩ := w.others u
  have := r.lower S (mem_avoids.mpr ⟨hs,hmiss⟩)
  by_cases eq : W.card = 3
  · exact TripleEnd.equal_three w r eq hk (by omega) hu
  exact unequal w r hk (by omega) hn hu

theorem triples (hn : 260 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADLowConclusion
