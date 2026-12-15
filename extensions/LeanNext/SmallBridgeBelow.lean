module

public import LeanNext.SmallBridgeNarrow

/-! Extra ranges below height sixteen using the repeated label costs.
Only the differences from SmallHeight.nextBoard are computed. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeLow
open Finset WorstPoint
open SmallHeight (nextBoard)
open StarIntervalTable (scan scan_block)
noncomputable section

variable {F : Family} {n k h : ℕ} {B Y : Block} {c u : ℤ}

def fresh (k h : ℕ) :=
  if k = 4 then
    if h = 6 then 158 else if h = 7 then 158 else if h = 8 then 158 else
    if h = 9 then 170 else if h = 10 then 178 else 300
  else if k = 5 then
    if h = 6 then 202 else if h = 7 then 194 else if h = 8 then 184 else
    if h = 9 then 194 else if h = 10 then 206 else if h = 11 then 214 else 300
  else if k = 6 then
    if h = 7 then 248 else if h = 8 then 227 else if h = 9 then 234 else
    if h = 10 then 243 else if h = 11 then 254 else if h = 12 then 260 else
    if h = 13 then 268 else if h = 14 then 274 else if h = 15 then 282 else 300
  else 300

def start (k h : ℕ) := min (nextBoard k h) (fresh k h)

def entry (k n h : ℕ) :=
  decide (n < fresh k h ∨ nextBoard k h ≤ n) || test n k h

def row (k n : ℕ) := scan (fun i => entry k n (6+i)) 10

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
theorem four : scan (fun i => row 4 (158+i)) 26 = true := by decide +kernel
theorem five : scan (fun i => row 5 (184+i)) 35 = true := by decide +kernel
theorem six1 : scan (fun i => row 6 (227+i)) 23 = true := by decide +kernel
theorem six2 : scan (fun i => row 6 (250+i)) 23 = true := by decide +kernel
theorem six3 : scan (fun i => row 6 (273+i)) 21 = true := by decide +kernel
end

set_option maxHeartbeats 8000000 in
theorem check (low : 4 ≤ k) (top : k ≤ 6) (hk : k ≤ h) (height : h ≤ 15)
    (old : n < nextBoard k h) (more : fresh k h ≤ n) (hi : n ≤ 299) :
    k < h ∧ 6 ≤ h ∧ test n k h = true := by
  have limits : k < h ∧ 6 ≤ h ∧
      ((k = 4 ∧ 158 ≤ n ∧ n < 184) ∨
       (k = 5 ∧ 184 ≤ n ∧ n < 219) ∨
       (k = 6 ∧ 227 ≤ n ∧ n < 294)) := by
    have card : fresh k h = 300 ∨ (k < h ∧ 6 ≤ h ∧
        ((k = 4 ∧ 158 ≤ fresh k h ∧ nextBoard k h ≤ 184) ∨
         (k = 5 ∧ 184 ≤ fresh k h ∧ nextBoard k h ≤ 219) ∨
         (k = 6 ∧ 227 ≤ fresh k h ∧ nextBoard k h ≤ 294))) := by
      have bound : 4 ≤ h := low.trans hk
      interval_cases k <;> interval_cases h <;> decide
    omega
  have pass : row k n = true := by
    rcases limits.2.2 with ⟨rfl,lo,up⟩ | ⟨rfl,lo,up⟩ | ⟨rfl,lo,up⟩
    · exact scan_block (f := row 4) (start := 158) (len := 26) four lo up
    · exact scan_block (f := row 5) (start := 184) (len := 35) five lo up
    by_cases a : n < 250
    · exact scan_block (f := row 6) (start := 227) (len := 23) six1 lo a
    by_cases b : n < 273
    · exact scan_block (f := row 6) (start := 250) (len := 23) six2 (by omega) b
    exact scan_block (f := row 6) (start := 273) (len := 21) six3 (by omega) up
  have res := scan_block (f := entry k n) (start := 6) (len := 10)
    (i := h) pass limits.2.1 (by omega)
  simp only [entry,Bool.or_eq_true,decide_eq_true_eq] at res
  exact ⟨limits.1,limits.2.1,res.resolve_left (by omega)⟩

theorem below (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (low : 4 ≤ Y.card) (top : Y.card ≤ 6)
    (height : B.card ≤ 15) (lo : 150 ≤ n) (hi : n ≤ 299)
    (startAt : start Y.card B.card ≤ n) : F.card ≤ szabo n := by
  by_cases old : nextBoard Y.card B.card ≤ n
  · exact SmallHeight.expanded w r hk low top height lo hi old
  have more : fresh Y.card B.card ≤ n := by unfold start at startAt; omega
  obtain ⟨lt,hm,ok⟩ := check low top hk height (by omega) more hi
  exact of_test w r low lt (by omega) (by omega) hm ok

set_option maxHeartbeats 4000000 in
theorem uniform (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (low : 4 ≤ Y.card) (top : Y.card ≤ 6)
    (height : B.card ≤ 15) (lo : 284 ≤ n) (hi : n ≤ 299) : F.card ≤ szabo n := by
  apply below w r hk low top height (by omega) hi
  refine le_trans ?_ lo
  have bound : 4 ≤ B.card := low.trans hk
  generalize Y.card = k at low top hk ⊢
  generalize B.card = h at height bound hk ⊢
  interval_cases k <;> interval_cases h <;> decide

end
end Conjectures.Erdos272.Middle.SmallBridgeLow
