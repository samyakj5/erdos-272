module

public import LeanNext.SmallBridgeWindow
public import LeanNext.SmallBridgeBelow
public import LeanNext.LargeHeightSepBoost

/-! Transfer the height-dependent ten-step obstruction price to
the avoider separator, also below the former cutoff sixteen. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeMedium
open Finset WorstPoint Holes CoverGraph
open StarIntervalTable (scan scan_block)
open SmallBridgeExtend (fees)
open LargeHeightSepBoost (charge raised)
open scoped Classical
noncomputable section

variable {n k h : ℕ} {F : Family} {B Y : Block} {c u : ℤ}

def start (k h : ℕ) :=
  if k = 4 ∧ 12 ≤ h then if h = 15 then 164 else 162 else
  if k = 5 ∧ 14 ≤ h then 202 else SmallBridgeLow.start k h

def entry (k n h : ℕ) :=
  decide (n < start k h ∨ SmallBridgeLow.start k h ≤ n) ||
    (decide (boundary n ≤ h) && LargeHeightSepTest.test n k h (charge n k h (fees n h)))

def four (n : ℕ) := scan (fun j => entry 4 n (12+j)) 4
def five (n : ℕ) := scan (fun j => entry 5 n (14+j)) 2

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
theorem a162 : scan (fun i => four (162+i)) 23 = true := by decide +kernel
theorem a185 : scan (fun i => four (185+i)) 23 = true := by decide +kernel
theorem a208 : scan (fun i => four (208+i)) 22 = true := by decide +kernel
theorem b202 : scan (fun i => five (202+i)) 27 = true := by decide +kernel
theorem b229 : scan (fun i => five (229+i)) 26 = true := by decide +kernel
end

private theorem covered (low : 4 ≤ k) (top : k ≤ 5) (height : h ≤ 15)
    (hn : start k h ≤ n) (old : ¬SmallBridgeLow.start k h ≤ n) :
    entry k n h = true ∧ n ≤ 254 := by
  have space : (k = 4 ∧ 12 ≤ h ∧ 162 ≤ n ∧ n < 230) ∨
      (k = 5 ∧ 14 ≤ h ∧ 202 ≤ n ∧ n < 255) := by
    have floor : 12 ≤ h := by unfold start at hn; split_ifs at hn <;> omega
    have bound : (k = 4 → SmallBridgeLow.start k h ≤ 230) ∧
        (k = 5 → SmallBridgeLow.start k h ≤ 255) := by
      interval_cases k <;> interval_cases h <;> decide
    unfold start at hn
    split_ifs at hn <;> omega
  rcases space with ⟨rfl,hm,bot,hi⟩|⟨rfl,hm,bot,hi⟩
  · have rows : four n = true := by
      by_cases l : n < 185
      · exact scan_block (f:=four) (start:=162) (len:=23) a162 bot l
      by_cases m : n < 208
      · exact scan_block (f:=four) (start:=185) (len:=23) a185 (by omega) m
      exact scan_block (f:=four) (start:=208) (len:=22) a208 (by omega) hi
    exact ⟨scan_block (f:=entry 4 n) (start:=12) (len:=4) rows hm (by omega),by omega⟩
  have rows : five n = true := by
    by_cases l : n < 229
    · exact scan_block (f:=five) (start:=202) (len:=27) b202 bot l
    exact scan_block (f:=five) (start:=229) (len:=26) b229 (by omega) hi
  exact ⟨scan_block (f:=entry 5 n) (start:=14) (len:=2) rows hm (by omega),by omega⟩

theorem bridge (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (low : 4 ≤ Y.card) (top : Y.card ≤ 5)
    (height : B.card ≤ 15) (lo : 150 ≤ n) (hi : n ≤ 299)
    (hn : start Y.card B.card ≤ n) : F.card ≤ szabo n := by
  by_cases old : SmallBridgeLow.start Y.card B.card ≤ n
  · exact SmallBridgeLow.below w r hk low (by omega) height lo hi old
  obtain ⟨ok,hu⟩ := covered low top height hn old
  simp only [entry,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨bound,test⟩ := ok.resolve_left (by omega)
  have := floor12 n
  apply LargeHeightSepTest.sufficient w r low (by omega) (by omega) (by omega) (by omega) test
  intro bad
  exact raised w r low (by omega) bad (demands w r low lo hu bound (by omega) bad)

end
end Conjectures.Erdos272.Middle.SmallBridgeMedium
