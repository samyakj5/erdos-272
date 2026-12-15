module

public import LeanNext.SevenBridgeSharp
public import LeanNext.SevenBridgeThreshold

/-!
The first alternative in Lemma lg:witness at k=8, h=8 or 9. The direct
second clipped price has slope less than one in the ordinary deficit.
Hence any counterexample has a sparse bottom layer and no smaller row.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset WorstPoint Holes ShortBound
open scoped Classical BigOperators
noncomputable section

variable {n h : ℕ} {F : Family} {B Y : Block} {c u : ℤ}

def eightGate (n h : ℕ) := signed n 8 &&
  decide (rate n 8 ≤ scale n ∧
    WorstPoint.Gram.base n 8 + 4 + 2*((44+h)*(n+4)+192-(44+h)*7) + overhead n 8 8 ≤
      4*(SmallHeight.pairs n+1+(n-1)/4))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem eight_checked : ∀ i : Fin 6, eightGate (294+i.val) 8 = true ∧
    eightGate (294+i.val) 9 = true := by decide +kernel

private theorem wide_eight (w : Witness F n c B) (r : Second F c u Y)
    (hw : Y.card ≤ B.card) (eight : Y.card = 8) (top : B.card ≤ 9)
    (lo : 294 ≤ n) (hi : n ≤ 299) (large : ∀ S ∈ F, 8 ≤ S.card)
    (wide : WorstPoint.Gram.Wide F n Y.card) : F.card ≤ szabo n := by
  have checks := eight_checked ⟨n-294,by omega⟩
  dsimp only at checks
  rw [show 294+(n-294) = n by omega] at checks
  have pass : eightGate n B.card = true := by
    rcases (by omega : B.card = 8 ∨ B.card = 9) with h | h
    · rw [h]; exact checks.1
    rw [h]; exact checks.2
  simp only [eightGate,Bool.and_eq_true,decide_eq_true_eq] at pass
  have sub : crooked F ⊆ F := filter_subset ..
  obtain ⟨D,size,cost⟩ := wide_hit w r (by omega) (by omega) hw lo wide sub
    (PairRay.Channel.rates (by omega : n ≤ 368) (by decide : 2 ≤ 2) (by decide))
  rw [eight] at size cost
  change PairRay.Hit.totalHit D (crooked F) 2 + (44+B.card)*7 ≤
    (44+B.card)*(n+4)+192 at cost
  have paid : WorstPoint.Gram.base n 8 + 4 +
      (2*PairRay.Hit.totalHit D (crooked F) 2 + overhead n 8 8) ≤ 4*szabo n := by
    have test : WorstPoint.Gram.base n 8 + 4 +
        2*((44+B.card)*(n+4)+192-(44+B.card)*7) + overhead n 8 8 ≤ 4*szabo n := by
      simpa only [SmallHeight.pairs,szabo,base,Nat.choose_two_right] using pass.2.2
    omega
  obtain ⟨p,data⟩ := w.data
  have os : ordinary F ⊆ F := step_sub (A:=regular F) Subset.rfl 1
  have fg := union_subset sub os
  have l : Data n 8 (ordinary F) (crooked F) p := ⟨data.atlas,w.inside.sub fg,w.good.sub fg,
    fun _ hs => (mem_crooked.mp hs).2,fun _ hs => large _ (sub hs)⟩
  have price := clip l size (by decide) pass.1
  have card : WorstPoint.Gram.base n 8 + 4 + 4*(crooked F).card ≤
      4*szabo n + deficit n (ordinary F) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < scale n from Nat.mul_pos (by decide) (by omega))
    linarith only [price,Nat.mul_le_mul_left (scale n) paid,
      Nat.mul_le_mul_right (deficit n (ordinary F)) pass.2.1]
  have split := regular_split w (by decide : 2 ≤ 8)
  have empty : smallProgressions F 8 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨hs,lt⟩ := mem_filter.mp hs
    exact lt.not_ge (large S (regular_sub _ hs))
  rw [empty,card_empty] at split
  have caps := sum_le_sum (s:=Icc 2 ((n-1)/(8-1))) (fun d hd =>
    step_capacity w (by decide : 2 ≤ 8) (show 0 < d by have := (mem_Icc.mp hd).1; omega))
  rw [← mul_sum,← cap_eq] at caps
  have eq := data.atlas.eq
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have family := split_regular F
  unfold WorstPoint.Gram.base at card
  omega

theorem eight (w : Witness F n c B) (r : Second F c u Y)
    (hw : Y.card ≤ B.card) (hk : Y.card = 8) (top : B.card ≤ 9)
    (lo : 294 ≤ n) (hi : n ≤ 299) :
    F.card ≤ szabo n ∨ WorstPoint.Gram.Sparse F n 8 := by
  by_cases large : ∀ S ∈ F, 8 ≤ S.card
  · rcases WorstPoint.Gram.split w r (by omega) (by omega) with hw' | hs
    · exact .inl (wide_eight w r hw hk top lo hi large hw')
    rw [hk] at hs
    exact .inr hs
  push Not at large
  obtain ⟨S,hs,small⟩ := large
  left
  apply short w r hw (by omega) (by omega) (by omega) lo hi hs
  rw [hk,cutoff,ite_eq_left rfl,ite_eq_left top]
  omega

end
end Conjectures.Erdos272.Middle.SevenBridge
