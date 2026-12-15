module

public import LeanNext.SmallBridgePenaltyBill
public import LeanNext.SmallBridgeWindowTest

/-! Retaining the shortfall gives the next three heights
below the ten-step uniform obstruction boundary. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgePenalty
open Finset WorstPoint Holes CoverGraph
open StarIntervalTable (scan scan_block)
open LargeHeightSepBoost (charge raised)
open scoped Classical
noncomputable section

variable {n k h : ℕ} {F : Family} {B Y : Block} {c u : ℤ}

def start (k h : ℕ) :=
  if k = 4 ∧ 9 ≤ h ∧ h ≤ 11 then if h = 9 then 164 else if h = 10 then 162 else 160 else
  if k = 5 ∧ 11 ≤ h ∧ h ≤ 13 then if h = 11 then 203 else 202 else
    SmallBridgeMedium.start k h

def entry (k n h : ℕ) :=
  decide (n < start k h ∨ SmallBridgeMedium.start k h ≤ n) ||
    (LargeHeightSepTest.test n k h (charge n k h (fees n h)))

def four (n : ℕ) := scan (fun j => entry 4 n (9+j)) 3
def five (n : ℕ) := scan (fun j => entry 5 n (11+j)) 3

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
theorem a160 : scan (fun i => four (160+i)) 14 = true := by decide +kernel
theorem a174 : scan (fun i => four (174+i)) 14 = true := by decide +kernel
theorem b202 : scan (fun i => five (202+i)) 16 = true := by decide +kernel
theorem b218 : scan (fun i => five (218+i)) 16 = true := by decide +kernel
end

set_option maxHeartbeats 1400000 in
private theorem covered (low : 4 ≤ k) (top : k ≤ 5) (_height : h ≤ 15)
    (hn : start k h ≤ n) (old : ¬SmallBridgeMedium.start k h ≤ n) :
    entry k n h = true ∧ n ≤ 254 ∧ 9 ≤ h := by
  have range' : 9 ≤ h ∧ h ≤ 13 := by unfold start at hn; split_ifs at hn <;> omega
  have tight : (k = 4 ∧ 9 ≤ h ∧ h ≤ 11 ∧ 160 ≤ n ∧ n < 188) ∨
      (k = 5 ∧ 11 ≤ h ∧ h ≤ 13 ∧ 202 ≤ n ∧ n < 234) := by
    obtain ⟨lo,hi⟩ := range'
    have bound : (k = 4 ∧ h ≤ 11 → SmallBridgeMedium.start k h ≤ 188) ∧
        (k = 5 → SmallBridgeMedium.start k h ≤ 234) := by
      interval_cases k <;> interval_cases h <;> decide
    unfold start at hn
    split_ifs at hn <;> omega
  rcases tight with ⟨rfl,hm,ht,bot,hi⟩|⟨rfl,hm,ht,bot,hi⟩
  · have rows : four n = true := by
      by_cases l : n < 174
      · exact scan_block (f:=four) (start:=160) (len:=14) a160 bot l
      exact scan_block (f:=four) (start:=174) (len:=14) a174 (by omega) hi
    exact ⟨scan_block (f:=entry 4 n) (start:=9) (len:=3) rows hm (by omega),by omega,hm⟩
  have rows : five n = true := by
    by_cases l : n < 218
    · exact scan_block (f:=five) (start:=202) (len:=16) b202 bot l
    exact scan_block (f:=five) (start:=218) (len:=16) b218 (by omega) hi
  exact ⟨scan_block (f:=entry 5 n) (start:=11) (len:=3) rows hm (by omega),by omega,by omega⟩

theorem bridge (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (low : 4 ≤ Y.card) (top : Y.card ≤ 5)
    (height : B.card ≤ 15) (lo : 150 ≤ n) (hi : n ≤ 299)
    (hn : start Y.card B.card ≤ n) : F.card ≤ szabo n := by
  by_cases old : SmallBridgeMedium.start Y.card B.card ≤ n
  · exact SmallBridgeMedium.bridge w r hk low top height lo hi old
  obtain ⟨ok,hu,bound⟩ := covered low top height hn old
  simp only [entry,Bool.or_eq_true,decide_eq_true_eq] at ok
  have test := ok.resolve_left (by omega)
  apply LargeHeightSepTest.sufficient w r low (by omega) (by omega) (by omega) (by omega) test
  intro bad
  exact raised w r low (by omega) bad (demands w r low lo hu bound (by omega) bad)

end
end Conjectures.Erdos272.Middle.SmallBridgePenalty
