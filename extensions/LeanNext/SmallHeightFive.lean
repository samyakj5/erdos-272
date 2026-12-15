module

public import LeanNext.SmallHeightSix

/-! The five-point counterpart. In the wide case even clipping at one
is sufficient. In the sparse case lift to six before clipping at two. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint Holes ShortBound PairRay.DescentArm
open scoped Classical BigOperators
noncomputable section

variable {n t Q E : ℕ} {F G : Family} {B Y : Block} {c u : ℤ}

set_option maxHeartbeats 600000 in
theorem five_hit (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (five : Y.card = 5) (lo : 10 ≤ n)
    (hg : G ⊆ F) (price : PairRay.Ridge.Price n t Q E) :
    ∃ D : Block, D.card ≤ 5 ∧ PairRay.Hit.totalHit D G t + (16+B.card)*4 ≤
      (16+B.card)*(n+1+Q) + 5*E := by
  have height := (card_le_card (w.inside (mem_avoids.mp w.misses).1)).trans_eq (card_board n)
  obtain ⟨I,X,p,z⟩ := pond_blocks w r hk height (by omega)
  have h := PairRay.Hit.lagoonCombine price z w.good w.inside hg (by omega)
  have e := twin_arithmetic z.lp z.short z.add z.low z.high
    (show 2*Y.card*1 ≤ n+1+Q by omega)
  have bill : PairRay.Hit.totalHit (I ∪ X) G t + twinSlots Y.card B.card*(Y.card-1) ≤
      twinSlots Y.card B.card*(n+1+Q) + Y.card*E := by linarith only [h,e]
  refine ⟨I ∪ X,(card_union_le ..).trans_eq (z.add.trans five),?_⟩
  rw [twinSlots,five] at bill
  exact bill

def wideFive (n h : ℕ) :=
  decide (1 + grid n 5 + ((14+h)*(n+1)-(14+h)*3) ≤ szabo n)

def sparseFive (n h : ℕ) :=
  scalar n 1 3 (n/4) (WorstPoint.Gram.base n 6 + 4*n)
    ((16+h)*(n+4)+120-(16+h)*4)
    (4*szabo n) ((16+h)*(n+1)-(16+h)*4)

theorem wide_five (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (five : Y.card = 5) (lo : 10 ≤ n)
    (wide : WorstPoint.Gram.Wide F n Y.card)
    (pass : wideFive n B.card = true) : F.card ≤ szabo n := by
  obtain ⟨I,X,T,z⟩ := wide
  have height := (card_le_card (w.inside (mem_avoids.mp w.misses).1)).trans_eq (card_board n)
  have first := WorstPoint.Gram.lagoonCombine w r (PairRay.Ridge.single n)
    (show crooked F ⊆ F from filter_subset ..) z (by omega) hk height (by omega)
  rw [WorstPoint.Gram.slots,five,show (5-1)*(5-2)+B.card+2 = 14+B.card by omega,
    Nat.add_zero (n+1)] at first
  have count := basic_hit w (G := crooked F) Subset.rfl (I ∪ X)
  have small := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := grids w r hk (by omega)
  rw [five] at reg
  have rows := split_regular F
  simp only [wideFive,decide_eq_true_eq] at pass
  omega

set_option maxHeartbeats 800000 in
theorem sparse_five (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (five : Y.card = 5) (lo : 10 ≤ n) (hi : n ≤ 368)
    (sparse : WorstPoint.Gram.Sparse F n Y.card)
    (pass : sparseFive n B.card = true) : F.card ≤ szabo n := by
  have hg : mainRows F 6 ⊆ F := (filter_subset ..).trans (filter_subset ..)
  obtain ⟨I,_,first⟩ := five_hit w r hk five lo hg (PairRay.Ridge.single n)
  rw [Nat.add_zero (n+1)] at first
  have count := basic_hit w (show mainRows F 6 ⊆ crooked F from filter_subset ..) I
  have small : (mainRows F 6).card ≤ (16+B.card)*(n+1)-(16+B.card)*4 := by omega
  obtain ⟨J,hj,second⟩ := five_hit w r hk five lo hg
    (PairRay.Channel.rates hi (by decide : 2 ≤ 2) (by decide))
  change PairRay.Hit.totalHit J (mainRows F 6) 2 + (16+B.card)*4 ≤
    (16+B.card)*(n+4)+120 at second
  obtain ⟨p,data⟩ := w.main_data (k := 6)
  have price := clip_two data hj (by decide)
  have bill : 1*(2*(mainRows F 6).card) ≤ 1*((16+B.card)*(n+4)+120-(16+B.card)*4)+
      (2*deficit n (ordinary F) + 4*1*(n/4)*(exterior n (ordinary F)).card + 2*3*1*(n/4)) := by
    refine price.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
    omega
  have space := data.atlas.space
  have cut := data.atlas.cut
  have area : (exterior n (ordinary F)).card*(2*n-(exterior n (ordinary F)).card) ≤
      deficit n (ordinary F) := by omega
  unfold sparseFive at pass
  have paid := scalar_sound (by omega : 0 < n) (by decide : 0 < 1)
    small (by omega) area bill pass
  rw [five] at sparse
  have rows := sparse.split_count w (by decide : 4 ≤ 5) le_rfl
  rw [show (5:ℕ)+1 = 6 by decide] at rows
  have steps := sum_le_sum (s:=Icc 2 ((n-1)/5)) (fun d hd =>
    step_capacity w (show 2 ≤ 6 by decide) (show 0 < d by have := (mem_Icc.mp hd).1; omega))
  rw [← mul_sum,← cap_eq] at steps
  have ord := data.atlas.eq
  unfold WorstPoint.Gram.base at paid
  rw [show (6:ℕ)-1 = 5 by decide] at paid
  omega

theorem first_five (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (five : Y.card = 5) (lo : 10 ≤ n) (hi : n ≤ 368)
    (wide : wideFive n B.card = true) (sparse : sparseFive n B.card = true) :
    F.card ≤ szabo n := by
  rcases WorstPoint.Gram.split w r (by omega) (by omega) with hw | hs
  · exact wide_five w r hk five lo hw wide
  exact sparse_five w r hk five lo hi hs sparse

end
end Conjectures.Erdos272.Middle.SmallHeight
