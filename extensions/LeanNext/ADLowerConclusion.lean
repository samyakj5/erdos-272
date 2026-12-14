module

public import LeanNext.ADLowConclusion
public import LeanNext.ADLowerCharge
public import LeanNext.ADLowerBlock
public import LeanNext.ADPure

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
In the preceding forty sizes use the 23:20 coprime-plane rate and
split the range of the avoidance minimum once more at the threshold
excluding the fourth visiting grid. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerConclusion
open Finset WorstPoint CoverGraph ReserveGrid StarNegative PairAggregate
open scoped BigOperators Classical
noncomputable section

variable {n m h U T D : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

def test (n m U T D : ℕ) : Bool :=
  let j := n-1-m
  decide (2*(133*n + 115*(U+T) + 12200*D) <
    230*(n+(n-1)/4) + 15*(j*(j-1)))

def casesAt (n : ℕ) : Bool :=
  test n (1+(n-1)/7) (4*(n-4)-4) (5*n/2) 6 &&
    test n (1+(n-1)/4) (4*(n-4)-4) 0 6 &&
    test n (1+(n-1)/3) (4*(n-4)-4) 0 3 &&
    test n ((2*n-1)/5) (4*(n-4)-4) 0 2 &&
    test n (1+n/2) (2*(n-4)) 0 2

set_option maxRecDepth 4000 in
theorem forty : ∀ i ∈ range 40, casesAt (220+i) = true := by decide +kernel

theorem checked (hn : 220 ≤ n) (hu : n ≤ 259) :
    test n (1+(n-1)/7) (4*(n-4)-4) (5*n/2) 6 = true ∧
    test n (1+(n-1)/4) (4*(n-4)-4) 0 6 = true ∧
    test n (1+(n-1)/3) (4*(n-4)-4) 0 3 = true ∧
    test n ((2*n-1)/5) (4*(n-4)-4) 0 2 = true ∧
    test n (1+n/2) (2*(n-4)) 0 2 = true := by
  have h := forty (n-220) (mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hn] at h
  simpa only [casesAt,Bool.and_eq_true,and_assoc] using h

theorem quote (ok : test n m U T D = true) (limit : h ≤ m) :
    133*n + 115*(U+T) + 12200*D < 115*(n+(n-1)/4) + 15*(n-1-h).choose 2 := by
  unfold test at ok
  have cost := of_decide_eq_true ok
  have eq := StarNegative.twice_eq (n-1-m)
  unfold StarNegative.twice at eq
  have le := Nat.choose_le_choose 2 (Nat.sub_le_sub_left limit (n-1))
  omega

theorem active_cap (w : Witness F n c W) (large : 1+(n-1)/(D+1) < W.card) :
    (StarEarly.active F c).card ≤ D := by
  have sub : StarEarly.active F c ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨hr,_,hpos⟩ := mem_filter.mp hd
    refine mem_Icc.mpr ⟨(mem_Icc.mp hr).1,?_⟩
    obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (visitors F c d).card from hpos)
    obtain ⟨ht,hn⟩ := mem_avoids.mp hs
    have hf := step_sub Subset.rfl d ht
    have size := w.lower S (mem_avoids.mpr ⟨hf,hn⟩)
    have span := ((byStep_line (F := F) Subset.rfl ht).bounds (w.inside hf)).2.2
    by_contra! bad
    have prod := Nat.mul_le_mul (show W.card-1 ≤ S.card-1 by omega) (show D+1 ≤ d by omega)
    have le : W.card-1 ≤ (n-1)/(D+1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < D+1)).mpr (by omega)
    omega
  exact (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)

def Reserve (F : Family) (n : ℕ) (c : ℤ) : Prop :=
  ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card

theorem charged (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 299) (blocked : Reserve F n c)
    (rate : (∑ d ∈ Icc 1 n, ADPure.rate ((n-1)/d)) ≤ 133*n)
    (graph : (avoidRows F c).card ≤ U)
    (tail : (∑ i ∈ Icc 1 n, countAt F c i) ≤ early F c + T)
    (grids : (StarEarly.active F c).card ≤ D)
    (price : 133*n + 115*(U+T) + 12200*D <
      115*(n+(n-1)/4) + 15*(n-1-W.card).choose 2) : F.card ≤ szabo n := by
  obtain ⟨B,ho,hq,reserve⟩ := blocked
  have cost := ADLowerCharge.selected w hr hn hu ho hq
    (show ADLowerCharge.Through ADPure.rate from fun h x y => ADPure.pure_grid h x y)
  have split := StarEarly.split_early F c
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have rows := UnequalHigh.partition w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold source at cost
  unfold szabo
  omega

theorem paid (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 220 ≤ n) (hu : n ≤ 259) (high : 4+(n-92)/12 < W.card)
    (limit : W.card ≤ m) (graph : (avoidRows F c).card ≤ U)
    (tail : (if W.card ≤ 1+(n-1)/7 then 5*n/2 else 0) ≤ T)
    (grids : (StarEarly.active F c).card ≤ D) (ok : test n m U T D = true) :
    F.card ≤ szabo n := by
  have blocked : Reserve F n c := by
    obtain ⟨B,ho,hq,reserve⟩ := ADLowerBlock.reserve_outside w hn hu high
    exact ⟨B,ho,hq,by omega⟩
  have ht := ADLowerBlock.tail w hn hu high
  exact charged w hr r hk (by omega) (by omega) blocked (ADPure.rate_sum hn hu)
    graph (ht.trans (Nat.add_le_add_left tail _)) grids (quote ok limit)

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 220 ≤ n) (hu : n ≤ 259) (high : 4+(n-92)/12 < W.card) :
    F.card ≤ szabo n := by
  obtain ⟨one,two,three,four,five⟩ := checked hn hu
  have graph := (CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w (by omega))
    (by omega)).1
  by_cases short : W.card ≤ 1+(n-1)/7
  · exact paid w hr r hk hn hu high short graph (by rw [ite_eq_left short])
      (ADLowConclusion.active_six F c) one
  have zero : (if W.card ≤ 1+(n-1)/7 then 5*n/2 else 0) ≤ 0 := by rw [ite_eq_right short]
  by_cases mid : W.card ≤ 1+(n-1)/4
  · exact paid w hr r hk hn hu high mid graph zero (ADLowConclusion.active_six F c) two
  by_cases near : W.card ≤ 1+(n-1)/3
  · exact paid w hr r hk hn hu high near graph zero (active_cap w (D := 3) (by omega)) three
  have few := ADLowConclusion.active_two w (by omega)
  by_cases tall : 2*n ≤ 5*W.card
  · by_cases many : UnequalHigh.lowBound n < (avoidRows F c).card
    · exact UnequalGap.large_graph w r hk hn (by omega) tall many
    by_contra! big
    exact big.not_ge (paid w hr r hk hn hu high (HeightConclusion.height w big)
      (le_of_not_gt many) zero few five)
  exact paid w hr r hk hn hu high (show W.card ≤ (2*n-1)/5 by omega) graph zero few four

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 220 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases upper : 260 ≤ n
  · exact ADLowConclusion.bound w r hk upper hu
  obtain ⟨S,hs,hmiss,hcard⟩ := w.others u
  have := r.lower S (mem_avoids.mpr ⟨hs,hmiss⟩)
  by_cases eq : W.card = 3
  · exact TripleEnd.equal_three w r eq hk (by omega) hu
  by_cases low : W.card ≤ 4+(n-92)/12
  · exact UnequalEnd.unequal_three w r hk (by omega) low (by omega) hu
  have hm : 4+(n-92)/12 < W.card := by omega
  have top : n ≤ 259 := by omega
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn top hm
  have h' := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn top (by simpa using hm)
  rwa [reflect_card] at h'

theorem triples (hn : 220 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADLowerConclusion
