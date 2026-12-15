module

public import LeanNext.SevenBridgeEight
public import LeanNext.SevenBridgeThird

/-!
The sparse case at second minimum eight in Proposition lg:seven.
The two-hit bound suffices if the deficit is at least 16000.
Below that point a third hit pays for the two-label rows by a
separate bound on the ordinary deficit.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset WorstPoint PairRay.DescentArm PairRay.Hit ShortBound Holes
open scoped Classical BigOperators
noncomputable section

variable {n t Q E : ℕ} {F G : Family} {B Y : Block} {c u : ℤ}

private theorem twin_eight (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 8) (order : Y.card ≤ B.card) (top : B.card ≤ 10)
    (lo : 294 ≤ n) (sub : G ⊆ F) (hd : PairRay.Ridge.Price n t Q E) :
    ∃ D : Block, D.card ≤ 8 ∧ totalHit D G t + 413 ≤ 59*(n+1+Q) + 8*E := by
  have height := (card_le_card (w.inside (mem_avoids.mp w.misses).1)).trans_eq (card_board n)
  obtain ⟨I,X,p,z⟩ := pond_blocks w r order height (by omega)
  have h := PairRay.Hit.lagoonCombine hd z w.good w.inside sub (by omega)
  have e := twin_arithmetic z.lp z.short z.add z.low z.high
    (show 2*Y.card*1 ≤ n+1+Q by omega)
  have bill : totalHit (I ∪ X) G t + twinSlots Y.card B.card*(Y.card-1) ≤
      twinSlots Y.card B.card*(n+1+Q) + Y.card*E := by linarith only [h,e]
  refine ⟨I ∪ X,(card_union_le ..).trans_eq (z.add.trans hk),?_⟩
  rw [twinSlots,hk] at bill
  change totalHit (I ∪ X) G t + (49+B.card)*7 ≤ (49+B.card)*(n+1+Q)+8*E at bill
  have prod := mul_nonneg (show 0 ≤ (10:ℤ)-B.card by omega)
    (show 0 ≤ (n:ℤ)+1+Q-7 by omega)
  zify at bill ⊢
  linarith only [prod,bill]

def sBase (n : ℕ) := WorstPoint.Gram.base n 9+4*n
def sTwo (n : ℕ) := 2*(59*(n+4)+192-413)+overhead n 9 8
def sThree (n : ℕ) := intercept n 9 8 (59*(n+12)+272-413) 5900
def sTarget (n : ℕ) := 4*(SmallHeight.pairs n+1+(n-1)/4)

def sTest (n : ℕ) := signed n 9 &&
  decide (rate n 9 ≤ scale n ∧ gradient n 9 3400 ≤ scale n ∧
    scale n*(sBase n+sTwo n)+rate n 9*16000 ≤ scale n*(sTarget n+16000) ∧
    sBase n+sThree n ≤ sTarget n)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem sChecked : ∀ i : Fin 6, sTest (294+i.val) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
private theorem sparse_price (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 8) (order : Y.card ≤ B.card) (top : B.card ≤ 10)
    (lo : 294 ≤ n) (hi : n ≤ 299)
    (fee : deficit n (ordinary F) ≤ 16000 → Fee n 9 8 5900 3400 (ordinary F)) :
    sBase n + 4*(mainRows F 9).card ≤ 4*szabo n + deficit n (ordinary F) := by
  have pass := sChecked ⟨n-294,by omega⟩
  dsimp only at pass
  rw [show 294+(n-294) = n by omega] at pass
  simp only [sTest,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨sign,one,two,upper,lower⟩ := pass
  have targ : sTarget n = 4*szabo n := by
    simp only [sTarget,SmallHeight.pairs,szabo,base,Nat.choose_two_right]
  rw [← targ]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < scale n from Nat.mul_pos (by decide) (by omega))
  obtain ⟨a,data⟩ := w.data
  have sub : mainRows F 9 ⊆ crooked F := filter_subset ..
  have gs : mainRows F 9 ⊆ F := sub.trans (filter_subset ..)
  have os : ordinary F ⊆ F := step_sub (A:=regular F) Subset.rfl 1
  have fg := union_subset gs os
  have l : Data n 9 (ordinary F) (mainRows F 9) a :=
    ⟨data.atlas,w.inside.sub fg,w.good.sub fg,fun _ hs => (mem_crooked.mp (sub hs)).2,
      fun _ hs => (mem_filter.mp hs).2⟩
  rcases le_total (deficit n (ordinary F)) 16000 with sm | lg
  · obtain ⟨D,size,cost⟩ := twin_eight w r hk order top lo gs
      (PairRay.Channel.rates (by omega : n ≤ 368) (by decide : 2 ≤ 3) (by decide))
    change totalHit D (mainRows F 9) 3 + 413 ≤ 59*(n+12)+272 at cost
    have charge := third_line l size (by decide) sign (fee sm)
    have mono : intercept n 9 8 (totalHit D (mainRows F 9) 3) 5900 ≤ sThree n := by
      unfold sThree intercept rounded
      omega
    linarith only [charge,Nat.mul_le_mul_left (scale n) lower,
      Nat.mul_le_mul_left (scale n) mono,Nat.mul_le_mul_right (deficit n (ordinary F)) two]
  obtain ⟨D,size,cost⟩ := twin_eight w r hk order top lo gs
    (PairRay.Channel.rates (by omega : n ≤ 368) (by decide : 2 ≤ 2) (by decide))
  change totalHit D (mainRows F 9) 2 + 413 ≤ 59*(n+4)+192 at cost
  have charge := clip l size (by decide) sign
  have mono : 2*totalHit D (mainRows F 9) 2 + overhead n 9 8 ≤ sTwo n := by
    unfold sTwo
    omega
  have diff := Nat.mul_le_mul_right (deficit n (ordinary F)-16000) one
  rw [Nat.mul_sub,Nat.mul_sub] at diff
  have low₁ := Nat.mul_le_mul_left (rate n 9) lg
  have low₂ := Nat.mul_le_mul_left (scale n) lg
  have slope : rate n 9*deficit n (ordinary F) + scale n*16000 ≤
      scale n*deficit n (ordinary F) + rate n 9*16000 := by omega
  linarith only [charge,Nat.mul_le_mul_left (scale n) mono,upper,slope]

theorem sparse_eight (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 8) (order : Y.card ≤ B.card) (top : B.card ≤ 10)
    (lo : 294 ≤ n) (hi : n ≤ 299)
    (sparse : WorstPoint.Gram.Sparse F n 8)
    (fee : deficit n (ordinary F) ≤ 16000 → Fee n 9 8 5900 3400 (ordinary F)) :
    F.card ≤ szabo n := by
  have price := sparse_price w r hk order top lo hi fee
  have rows := sparse.split_count w (by decide : 4 ≤ 8) le_rfl
  rw [show (8:ℕ)+1 = 9 by decide] at rows
  have caps := sum_le_sum (s:=Icc 2 ((n-1)/8)) (fun d hd =>
    step_capacity w (by decide : 2 ≤ 9) (show 0 < d by have := (mem_Icc.mp hd).1; omega))
  rw [← mul_sum,← cap_eq] at caps
  obtain ⟨a,data⟩ := w.data
  have eq := data.atlas.eq
  unfold sBase WorstPoint.Gram.base at price
  rw [show (9:ℕ)-1 = 8 by decide] at price
  omega

end
end Conjectures.Erdos272.Middle.SevenBridge
