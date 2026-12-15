module

public import LeanNext.SmallHeightFinal
public import LeanNext.SmallHeightInterior

/-! The one exceptional board in the monotone four-point tie range.
Under excess the entire board must be in the ordinary union, making
the cutoff-five two-label price available. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint Holes ShortBound PairRay.DescentArm
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {B Y : Block} {c u : ℤ}

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
theorem numerical151 :
    4*(1+tieMax 151 4 3)+regularCap 151 4 ≤ 4*szabo 151+200 ∧
    1 + grid 151 4 + 1800 ≤ szabo 151 := by
  simp only [szabo,base,Nat.choose_two_right]
  decide +kernel

theorem full151 (w : Witness F 151 c B) (r : Second F c u Y)
    (four : Y.card = 4) (tie4 : B.card = 4) (bad : szabo 151 < F.card) :
    deficit 151 (ordinary F) ≤ 200 ∧ (exterior 151 (ordinary F)).card = 0 := by
  obtain ⟨j,hj,small,rows⟩ := tie w r (four.trans tie4.symm)
  rw [four] at rows small
  have cap := rows.trans (tie_le (t := 3) hj (by omega))
  have reg := r.regular_cap w (show 2 ≤ 4 by decide) four.ge (by omega)
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have split := split_regular F
  have nums := numerical151.1
  have loss : deficit 151 (ordinary F) ≤ 200 := by omega
  obtain ⟨p,data⟩ := w.data
  have cut := data.atlas.cut
  have area := data.atlas.space
  rw [show 2*(151:ℕ) = 302 by decide] at area
  let o := (exterior 151 (ordinary F)).card
  have bill : o*(302-o) ≤ 200 := by unfold o; omega
  have low := Nat.mul_le_mul_left o (show 151 ≤ 302-o by unfold o; omega)
  refine ⟨loss,?_⟩
  change o = 0
  by_contra no
  have eq : o = 1 := by omega
  rw [eq] at bill
  omega

set_option maxHeartbeats 1000000 in
theorem four151 (w : Witness F 151 c B) (r : Second F c u Y)
    (four : Y.card = 4) (tie4 : B.card = 4) : F.card ≤ szabo 151 := by
  by_contra! bad
  have hk := (four.trans tie4.symm).le
  have reg := grids w r hk (by omega)
  rw [four] at reg
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have count := split_regular F
  have limit := numerical151.2
  rcases WorstPoint.Gram.split w r (by omega) (by omega) with wide | sparse
  · obtain ⟨I,X,T,z⟩ := wide
    have first := WorstPoint.Gram.lagoonCombine w r (PairRay.Ridge.single 151)
      (show crooked F ⊆ F from filter_subset ..) z (by omega) hk (by omega) (by omega)
    rw [WorstPoint.Gram.slots,four,tie4] at first
    have cap := basic_hit w (G := crooked F) Subset.rfl (I ∪ X)
    omega
  obtain ⟨loss,empty⟩ := full151 w r four tie4 bad
  obtain ⟨p,data⟩ := w.main_data (k := 5)
  obtain ⟨I,X,v,z⟩ := pond_blocks w r hk (by omega) (by omega)
  have sub : mainRows F 5 ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have hd := PairRay.Channel.rates (by decide : 151 ≤ 368) (by decide : 2 ≤ 2) (by decide)
  have h := PairRay.Hit.lagoonCombine hd z w.good w.inside sub (by omega)
  have e := twin_arithmetic z.lp z.short z.add z.low z.high
    (show 2*Y.card*1 ≤ 151+1+PairRay.Channel.channelBase 2 by rw [four]; decide)
  have bill : PairRay.Hit.totalHit (I ∪ X) (mainRows F 5) 2 +
      twinSlots Y.card B.card*(Y.card-1) ≤
      twinSlots Y.card B.card*(151+1+PairRay.Channel.channelBase 2) +
      Y.card*PairRay.Channel.channelExcess 2 := by linarith only [h,e]
  rw [twinSlots,four,tie4] at bill
  change PairRay.Hit.totalHit (I ∪ X) (mainRows F 5) 2 + 39 ≤ 2111 at bill
  have size : (I ∪ X).card ≤ 4 := (card_union_le ..).trans_eq (z.add.trans four)
  have price := inner_clip data size empty (by decide)
  have reduce : (crooked F).card ≤ (WorstPoint.Gram.exactSize F Y.card).card +
      (mainRows F 5).card := by
    apply count_union
    intro S hs
    have sf := (mem_crooked.mp hs).1
    rcases eq_or_lt_of_le (sparse.large S sf) with eq | lt
    · exact .inl (mem_filter.mpr ⟨sf,eq.symm⟩)
    exact .inr (mem_filter.mpr ⟨hs,by omega⟩)
  have bound := sparse.bound
  omega

/-- First board of each interval through 299. The value 300 denotes an
unused position. The hypotheses in the next theorem enforce the domain. -/
def firstBoard (k h : ℕ) : ℕ :=
  if k = 4 ∧ h = 4 then 150 else
  if k = 4 ∧ h = 5 then 164 else
  if k = 5 ∧ h = 5 then 218 else
  if k = 5 ∧ h = 6 then 228 else
  if k = 6 ∧ h = 6 then 284 else
  if k = 6 ∧ h = 7 then 294 else
  if k = 6 ∧ h = 13 then 282 else
  if k = 6 ∧ h = 14 then 290 else
  if k = 6 ∧ h = 15 then 298 else start k h

set_option maxHeartbeats 3000000 in
theorem table {n : ℕ} (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (low : 4 ≤ Y.card) (top : Y.card ≤ 6)
    (height : B.card ≤ 15) (lo : 150 ≤ n) (hi : n ≤ 299)
    (startAt : firstBoard Y.card B.card ≤ n) : F.card ≤ szabo n := by
  by_cases four : Y.card = 4 ∧ B.card = 4
  · by_cases one : n = 151
    · subst n
      exact four151 w r four.1 four.2
    apply close w r hk lo hi
    by_cases zero : n = 150
    · exact .inr (.inl ⟨four.1,four.2,zero⟩)
    have cap : 4 ≤ ceiling4 n := by unfold ceiling4; split_ifs <;> decide
    exact .inl (.inl (.inl ⟨four.1,by omega,by omega⟩))
  apply close w r hk lo hi
  unfold firstBoard at startAt
  rw [ite_eq_right four] at startAt
  split at startAt
  next eq =>
    have cap : 5 ≤ ceiling4 n := by unfold ceiling4; split_ifs <;> omega
    exact .inl (.inl (.inl ⟨eq.1,by omega,by omega⟩))
  split at startAt
  next eq => exact .inr (.inr (.inl ⟨eq.1,.inl ⟨eq.2,startAt⟩⟩))
  split at startAt
  next eq => exact .inr (.inr (.inl ⟨eq.1,.inr ⟨eq.2,startAt⟩⟩))
  split at startAt
  next eq => exact .inr (.inr (.inr ⟨eq.1,.inl ⟨eq.2,startAt⟩⟩))
  split at startAt
  next eq => exact .inr (.inr (.inr ⟨eq.1,.inr ⟨eq.2,startAt⟩⟩))
  split at startAt
  next eq => exact .inl (.inr ⟨eq.1,.inl ⟨eq.2,startAt⟩⟩)
  split at startAt
  next eq => exact .inl (.inr ⟨eq.1,.inr (.inl ⟨eq.2,startAt⟩)⟩)
  split at startAt
  next eq => exact .inl (.inr ⟨eq.1,.inr (.inr ⟨eq.2,startAt⟩)⟩)
  exact .inl (.inl (.inr (.inr ⟨low,top,by omega,by omega,height,startAt⟩)))

end
end Conjectures.Erdos272.Middle.SmallHeight
