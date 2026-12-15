module

public import LeanNext.SmallBridgeBelow

/-! Apply the repeated-label estimate also at equal minima. In the
sparse case the exact size-six layer is settled before clipping. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeLow
open Finset WorstPoint Holes
open SmallHeight (basic_hit short_six twin_hit wide_hit)
open SevenBridge (scale signed overhead rate)
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {F : Family} {B Y : Block} {c u : ℤ}

def wideTest (n h : ℕ) :=
  signed n 6 && paid (scale n) (rate n 6) (regularCap n 6+4) 0
    (2*((22+h)*(n+4)+144-(22+h)*4)+2*(n-2)+overhead n 6 6) 0
    ((22+h)*(n+1)-(22+h)*4) (4*(SmallHeight.pairs n+1+(n-1)/4))

def sparseTest (n h : ℕ) :=
  signed n 7 && paid (scale n) (rate n 7) (WorstPoint.Gram.base n 7+4*n) 0
    (2*((25+h)*(n+4)+144-(25+h)*5)+overhead n 7 6) 0
    ((25+h)*(n+1)-(25+h)*5) (4*(SmallHeight.pairs n+1+(n-1)/4))

private theorem retain (w : Witness F n c B) (r : Second F c u Y)
    (six : Y.card = 6) {D : Block}
    (size : D.card ≤ 6) (pass : signed n 6 = true) :
    scale n*(4*(crooked F).card) ≤
      scale n*(2*PairRay.Hit.totalHit D (crooked F) 2+2*(n-2)+overhead n 6 6) +
        rate n 6*deficit n (ordinary F) := by
  let K := mainRows F 6
  let L := (crooked F).filter fun S => ¬6 ≤ S.card
  have sub : L ⊆ crooked F := filter_subset ..
  have fee (S : Block) (hs : S ∈ L) : 1 ≤ PairRay.Hit.raised D 2 S := by
    obtain ⟨sf,no⟩ := mem_crooked.mp (sub hs)
    unfold PairRay.Hit.raised
    split
    · exact le_min (by decide) (card_pos.mpr (fringe_ne (w.good.ne w.many sf) no))
    decide
  have cost : L.card ≤ PairRay.Hit.totalHit D L 2 := by
    simpa only [PairRay.Hit.totalHit,sum_const,smul_eq_mul,mul_one] using sum_le_sum fee
  have split : K.card+L.card = (crooked F).card := card_filter_add_card_filter_not _
  have eq : PairRay.Hit.totalHit D K 2 + PairRay.Hit.totalHit D L 2 =
      PairRay.Hit.totalHit D (crooked F) 2 :=
    sum_filter_add_sum_filter_not (crooked F) (fun S => 6 ≤ S.card) (PairRay.Hit.raised D 2)
  obtain ⟨a,data⟩ := w.main_data (k := 6)
  have bill := SevenBridge.clip data size (by decide) pass
  have rem : (crooked F).card ≤ n-2+K.card := short_six w r six
  have transfer : 4*(crooked F).card + 2*PairRay.Hit.totalHit D K 2 ≤
      4*K.card + 2*PairRay.Hit.totalHit D (crooked F) 2 + 2*(n-2) := by omega
  unfold K at transfer
  linarith only [bill,Nat.mul_le_mul_left (scale n) transfer]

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
  obtain ⟨J,hj,second⟩ := wide_hit w r hk six lo wide
    (show crooked F ⊆ F from filter_subset ..)
    (PairRay.Channel.rates hi (by decide : 2 ≤ 2) (by decide))
  change PairRay.Hit.totalHit J (crooked F) 2 + (22+B.card)*4 ≤
    (22+B.card)*(n+4)+144 at second
  have fee : PairRay.Hit.totalHit J (crooked F) 2 ≤
      (22+B.card)*(n+4)+144-(22+B.card)*4 := by omega
  simp only [wideTest,Bool.and_eq_true] at pass
  have price := retain w r six hj pass.1
  have bill : scale n*(4*(crooked F).card) ≤
      scale n*(2*((22+B.card)*(n+4)+144-(22+B.card)*4)+2*(n-2)+overhead n 6 6) +
        rate n 6*deficit n (ordinary F) := by
    linarith only [price,Nat.mul_le_mul_left (scale n) fee]
  have fit := paid_sound (X:=0) (show 0 < scale n by unfold scale; omega) small
    le_rfl (by omega) bill pass.2
  unfold SmallHeight.pairs at fit
  simp only [← Nat.choose_two_right] at fit
  unfold szabo base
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
  simp only [sparseTest,Bool.and_eq_true] at pass
  have price := SevenBridge.clip data hj (by decide) pass.1
  have fee : PairRay.Hit.totalHit J (mainRows F 7) 2 ≤
      (25+B.card)*(n+4)+144-(25+B.card)*5 := by omega
  have bill : scale n*(4*(mainRows F 7).card) ≤
      scale n*(2*((25+B.card)*(n+4)+144-(25+B.card)*5)+overhead n 7 6) +
        rate n 7*deficit n (ordinary F) := by
    linarith only [price,Nat.mul_le_mul_left (scale n) fee]
  have fit := paid_sound (X:=0) (show 0 < scale n by unfold scale; omega) small
    le_rfl (by omega) bill pass.2
  unfold SmallHeight.pairs at fit
  simp only [← Nat.choose_two_right] at fit
  unfold szabo base
  rw [six] at sparse
  have rows := sparse.split_count w (by decide : 4 ≤ 6) le_rfl
  rw [show (6:ℕ)+1 = 7 by decide] at rows
  have steps := sum_le_sum (s:=Icc 2 ((n-1)/6)) (fun d hd =>
    step_capacity w (show 2 ≤ 7 by decide) (show 0 < d by have := (mem_Icc.mp hd).1; omega))
  rw [← mul_sum,← cap_eq] at steps
  have ord := data.atlas.eq
  unfold WorstPoint.Gram.base at fit
  rw [show (7:ℕ)-1 = 6 by decide] at fit
  omega

theorem first_six (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (six : Y.card = 6) (lo : 12 ≤ n) (hi : n ≤ 368)
    (wide : wideTest n B.card = true) (sparse : sparseTest n B.card = true) :
    F.card ≤ szabo n := by
  rcases WorstPoint.Gram.split w r (by omega) (by omega) with hw | hs
  · exact wide_six w r hk six lo hi hw wide
  exact sparse_six w r hk six lo hi hs sparse

end
end Conjectures.Erdos272.Middle.SmallBridgeLow
