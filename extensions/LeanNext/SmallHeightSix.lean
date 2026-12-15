module

public import LeanNext.SmallHeightWeight
public import Conjectures.Erdos272.LagoonOne
public import Conjectures.Erdos272.DescentGramRegular

/-! At equal or nearby minima use both halves of Gram.split.
In the sparse case the entire six-point layer is paid before clipping.
Otherwise clip all crooked rows of size at least six, and keep the
unweighted ceiling on the full crooked family, including short rows. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint Holes ShortBound PairRay.DescentArm
open scoped Classical BigOperators
noncomputable section

variable {n t Q E : ℕ} {F G : Family} {B Y D : Block} {c u : ℤ}

theorem basic_hit (w : Witness F n c B) (hg : G ⊆ crooked F) (D : Block) :
    G.card ≤ PairRay.Hit.totalHit D G 1 := by
  have bound (S : Block) (hs : S ∈ G) : 1 ≤ PairRay.Hit.raised D 1 S := by
    obtain ⟨sf,no⟩ := mem_crooked.mp (hg hs)
    unfold PairRay.Hit.raised
    split
    · exact le_min le_rfl (card_pos.mpr (fringe_ne (w.good.ne w.many sf) no))
    exact le_rfl
  simpa only [PairRay.Hit.totalHit,sum_const,smul_eq_mul,mul_one] using sum_le_sum bound

theorem short_six (w : Witness F n c B) (r : Second F c u Y) (six : Y.card = 6) :
    (crooked F).card ≤ (n-2) + (mainRows F 6).card := by
  let L := (crooked F).filter (fun S => S.card < 6)
  have split : (crooked F).card ≤ L.card + (mainRows F 6).card := by
    apply count_union
    intro S hs
    rcases lt_or_ge S.card 6 with lt | ge
    · exact .inl (mem_filter.mpr ⟨hs,lt⟩)
    exact .inr (mem_filter.mpr ⟨hs,ge⟩)
  refine split.trans (Nat.add_le_add_right ?_ _)
  by_cases live : L.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp live,card_empty]; exact Nat.zero_le _
  have lf : L ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have both (S : Block) (hs : S ∈ L) : c ∈ S ∧ u ∈ S :=
    WitnessSplit.short_points w r (lf hs) (by have := (mem_filter.mp hs).2; omega)
  have := PairRay.fixed_pair (w.good.sub lf) (w.inside.sub lf)
    (fun {_} hs => (both _ hs).1) (fun {_} hs => (both _ hs).2) r.diff
    (fun _ hs => (mem_crooked.mp (mem_filter.mp hs).1).2) live
  omega

theorem wide_hit (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (six : Y.card = 6) (lo : 12 ≤ n)
    (wide : WorstPoint.Gram.Wide F n Y.card) (hg : G ⊆ F)
    (price : PairRay.Ridge.Price n t Q E) :
    ∃ D : Block, D.card ≤ 6 ∧ PairRay.Hit.totalHit D G t + (22+B.card)*4 ≤
      (22+B.card)*(n+1+Q) + 6*E := by
  obtain ⟨I,X,T,z⟩ := wide
  have height := (card_le_card (w.inside (mem_avoids.mp w.misses).1)).trans_eq (card_board n)
  have result := WorstPoint.Gram.lagoonCombine w r price hg z (by omega) hk height (by omega)
  have hs := z.add
  have hx := z.either
  refine ⟨I ∪ X,(card_union_le ..).trans (by omega),?_⟩
  rw [WorstPoint.Gram.slots,six,show (6-1)*(6-2)+B.card+2 = 22+B.card by omega] at result
  exact result

set_option maxHeartbeats 600000 in
theorem twin_hit (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (six : Y.card = 6) (lo : 12 ≤ n)
    (hg : G ⊆ F) (price : PairRay.Ridge.Price n t Q E) :
    ∃ D : Block, D.card ≤ 6 ∧ PairRay.Hit.totalHit D G t + (25+B.card)*5 ≤
      (25+B.card)*(n+1+Q) + 6*E := by
  have height := (card_le_card (w.inside (mem_avoids.mp w.misses).1)).trans_eq (card_board n)
  obtain ⟨I,X,p,z⟩ := pond_blocks w r hk height (by omega)
  have h := PairRay.Hit.lagoonCombine price z w.good w.inside hg (by omega)
  have e := twin_arithmetic z.lp z.short z.add z.low z.high
    (show 2*Y.card*1 ≤ n+1+Q by omega)
  have bill : PairRay.Hit.totalHit (I ∪ X) G t + twinSlots Y.card B.card*(Y.card-1) ≤
      twinSlots Y.card B.card*(n+1+Q) + Y.card*E := by linarith only [h,e]
  refine ⟨I ∪ X,(card_union_le ..).trans_eq (z.add.trans six),?_⟩
  rw [twinSlots,six] at bill
  exact bill

def wideTest (n h : ℕ) :=
  scalar n 1 4 (n/4) (regularCap n 6 + 4)
    ((22+h)*(n+4)+144-(22+h)*4+2*(n-2))
    (4*szabo n) ((22+h)*(n+1)-(22+h)*4)

def sparseTest (n h : ℕ) :=
  scalar n 2 4 (n/5) (WorstPoint.Gram.base n 7 + 4*n)
    ((25+h)*(n+4)+144-(25+h)*5)
    (4*szabo n) ((25+h)*(n+1)-(25+h)*5)

set_option maxHeartbeats 800000 in
theorem wide_six (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (six : Y.card = 6) (lo : 12 ≤ n) (hi : n ≤ 368)
    (wide : WorstPoint.Gram.Wide F n Y.card)
    (pass : wideTest n B.card = true) : F.card ≤ szabo n := by
  obtain ⟨I,_,first⟩ := wide_hit w r hk six lo wide (show crooked F ⊆ F from filter_subset ..)
    (PairRay.Ridge.single n)
  rw [Nat.add_zero (n+1)] at first
  have count := basic_hit w (G := crooked F) Subset.rfl I
  have small : (crooked F).card ≤ (22+B.card)*(n+1)-(22+B.card)*4 := by omega
  have hg : mainRows F 6 ⊆ F := (filter_subset ..).trans (filter_subset ..)
  obtain ⟨J,hj,second⟩ := wide_hit w r hk six lo wide hg
    (PairRay.Channel.rates hi (by decide : 2 ≤ 2) (by decide))
  change PairRay.Hit.totalHit J (mainRows F 6) 2 + (22+B.card)*4 ≤
    (22+B.card)*(n+4)+144 at second
  obtain ⟨p,data⟩ := w.main_data (k := 6)
  have price := clip_two data hj (by decide)
  have rem := short_six w r six
  have bill : 1*(2*(crooked F).card) ≤ 1*((22+B.card)*(n+4)+144-(22+B.card)*4+2*(n-2))+
      (2*deficit n (ordinary F) + 4*1*(n/4)*(exterior n (ordinary F)).card + 2*4*1*(n/4)) := by
    change 1*(2*(mainRows F 6).card) ≤ 1*PairRay.Hit.totalHit J (mainRows F 6) 2+
      (2*deficit n (ordinary F) + 4*1*(n/4)*(exterior n (ordinary F)).card + 2*4*1*(n/4)) at price
    omega
  have space := data.atlas.space
  have cut := data.atlas.cut
  have area : (exterior n (ordinary F)).card*(2*n-(exterior n (ordinary F)).card) ≤
      deficit n (ordinary F) := by omega
  unfold wideTest at pass
  have paid := scalar_sound (by omega : 0 < n) (by decide : 0 < 1)
    small (by omega) area bill pass
  have reg := r.regular_cap w (show 2 ≤ 6 by decide) (by omega) hk
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have family := split_regular F
  omega

set_option maxHeartbeats 800000 in
theorem sparse_six (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (six : Y.card = 6) (lo : 12 ≤ n) (hi : n ≤ 368)
    (sparse : WorstPoint.Gram.Sparse F n Y.card)
    (pass : sparseTest n B.card = true) : F.card ≤ szabo n := by
  have hg : mainRows F 7 ⊆ F := (filter_subset ..).trans (filter_subset ..)
  obtain ⟨I,_,first⟩ := twin_hit w r hk six lo hg (PairRay.Ridge.single n)
  rw [Nat.add_zero (n+1)] at first
  have count := basic_hit w (show mainRows F 7 ⊆ crooked F from filter_subset ..) I
  have small : (mainRows F 7).card ≤ (25+B.card)*(n+1)-(25+B.card)*5 := by omega
  obtain ⟨J,hj,second⟩ := twin_hit w r hk six lo hg
    (PairRay.Channel.rates hi (by decide : 2 ≤ 2) (by decide))
  change PairRay.Hit.totalHit J (mainRows F 7) 2 + (25+B.card)*5 ≤
    (25+B.card)*(n+4)+144 at second
  obtain ⟨p,data⟩ := w.main_data (k := 7)
  have price := clip_two data hj (by decide)
  have bill : 2*(2*(mainRows F 7).card) ≤ 2*((25+B.card)*(n+4)+144-(25+B.card)*5)+
      (2*deficit n (ordinary F) + 4*2*(n/5)*(exterior n (ordinary F)).card + 2*4*2*(n/5)) := by
    refine price.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
    omega
  have space := data.atlas.space
  have cut := data.atlas.cut
  have area : (exterior n (ordinary F)).card*(2*n-(exterior n (ordinary F)).card) ≤
      deficit n (ordinary F) := by omega
  unfold sparseTest at pass
  have paid := scalar_sound (by omega : 0 < n) (by decide : 0 < 2)
    small (by omega) area bill pass
  rw [six] at sparse
  have rows := sparse.split_count w (by decide : 4 ≤ 6) le_rfl
  rw [show (6:ℕ)+1 = 7 by decide] at rows
  have steps := sum_le_sum (s:=Icc 2 ((n-1)/6)) (fun d hd =>
    step_capacity w (show 2 ≤ 7 by decide) (show 0 < d by have := (mem_Icc.mp hd).1; omega))
  rw [← mul_sum,← cap_eq] at steps
  have ord := data.atlas.eq
  unfold WorstPoint.Gram.base at paid
  rw [show (7:ℕ)-1 = 6 by decide] at paid
  omega

theorem first_six (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (six : Y.card = 6) (lo : 12 ≤ n) (hi : n ≤ 368)
    (wide : wideTest n B.card = true) (sparse : sparseTest n B.card = true) :
    F.card ≤ szabo n := by
  rcases WorstPoint.Gram.split w r (by omega) (by omega) with hw | hs
  · exact wide_six w r hk six lo hi hw wide
  exact sparse_six w r hk six lo hi hs sparse

end
end Conjectures.Erdos272.Middle.SmallHeight
