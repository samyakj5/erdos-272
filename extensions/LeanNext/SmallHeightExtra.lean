module

public import LeanNext.SmallHeightFour
public import LeanNext.SmallHeightNarrow
public import LeanNext.SmallHeightWide

/-! Further intervals at strict minima, requiring both witness
alternatives to be certified. Leave the original table unchanged. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint CoverGraph
open scoped Classical
noncomputable section

variable {F : Family} {k h n j t : ℕ} {B Y : Block} {c u : ℤ}

def extra (k h : ℕ) : ℕ :=
  if k = 4 then
    if h = 6 then 162 else if h = 7 then 164 else if h = 8 then 172 else
    if h = 9 then 178 else if h = 10 then 184 else 300
  else if k = 5 then
    if h = 6 then 219 else if h = 7 then 218 else if h = 8 then 218 else
    if h = 9 then 218 else if h = 10 then 218 else if h = 11 then 219 else
    if h = 12 then 222 else if h = 13 then 234 else if h = 14 then 244 else
    if h = 15 then 255 else 300
  else if k = 6 then
    if h = 8 then 290 else if h = 9 then 282 else if h = 10 then 275 else
    if h = 11 then 268 else if h = 12 then 263 else if h = 13 then 272 else
    if h = 14 then 282 else if h = 15 then 292 else 300
  else 300

def nextBoard (k h : ℕ) := min (firstBoard k h) (extra k h)

def fasterWide (n k h : ℕ) :=
  scalar n (h-5) (k-2) (n/(h-2)) (regularCap n k+4)
    (wideRaised n k h + (pairs (n-1)-pairs (n-1-h)))
    (4*(pairs n+1+(n-1)/4)) (widePlain n k h)

theorem fasterWide_eq (n k h : ℕ) : fasterWide n k h = heavyWide n k h := by
  simp only [fasterWide,heavyWide,firstPrice,szabo,base,Nat.choose_two_right,pairs]

def extraScan (k n : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 =>
    (decide (n < extra k (i+6) ∨ firstBoard k (i+6) ≤ n) ||
      (fasterWide n k (i+6) && narrowTest n k (i+6))) && extraScan k n i

theorem extraScan_sound (pass : extraScan k n t = true) (hl : 6 ≤ h) (hu : h < t+6)
    (more : extra k h ≤ n) (old : n < firstBoard k h) :
    heavyWide n k h = true ∧ narrowTest n k h = true := by
  induction t with
  | zero => omega
  | succ j ih =>
    simp only [extraScan,Bool.and_eq_true] at pass
    by_cases he : h = j+6
    · subst h
      have entry := pass.1
      simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,fasterWide_eq] at entry
      exact entry.resolve_left (by omega)
    exact ih pass.2 (by omega)

def extraRows (k j : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => extraScan k (j+i) 10 && extraRows k j i

theorem extraRows_sound (pass : extraRows k j t = true) (lo : j ≤ n) (hi : n < j+t) :
    extraScan k n 10 = true := by
  induction t with
  | zero => omega
  | succ i ih =>
    simp only [extraRows,Bool.and_eq_true] at pass
    by_cases he : n = j+i
    · subst n
      exact pass.1
    exact ih pass.2 (by omega)

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
theorem extraFour : extraRows 4 162 24 = true := by decide +kernel
theorem extraFive : extraRows 5 218 44 = true := by decide +kernel
theorem extraSix : extraRows 6 263 35 = true := by decide +kernel
end

set_option maxHeartbeats 8000000 in
theorem extraCheck (low : 4 ≤ k) (top : k ≤ 6) (hk : k ≤ h) (height : h ≤ 15)
    (old : n < firstBoard k h) (more : extra k h ≤ n) (hi : n ≤ 299) :
    k < h ∧ 6 ≤ h ∧ heavyWide n k h = true ∧ narrowTest n k h = true := by
  have limits : k < h ∧ 6 ≤ h ∧
      ((k = 4 ∧ 162 ≤ n ∧ n < 186) ∨
       (k = 5 ∧ 218 ≤ n ∧ n < 262) ∨
       (k = 6 ∧ 263 ≤ n ∧ n < 298)) := by
    have card : extra k h = 300 ∨ (k < h ∧ 6 ≤ h ∧
        ((k = 4 ∧ 162 ≤ extra k h ∧ firstBoard k h ≤ 186) ∨
         (k = 5 ∧ 218 ≤ extra k h ∧ firstBoard k h ≤ 262) ∨
         (k = 6 ∧ 263 ≤ extra k h ∧ firstBoard k h ≤ 298))) := by
      have lowH : 4 ≤ h := low.trans hk
      interval_cases k <;> interval_cases h <;> decide
    omega
  refine ⟨limits.1,limits.2.1,extraScan_sound (t := 10) ?_ limits.2.1 (by omega) more old⟩
  rcases limits.2.2 with ⟨rfl,lo,up⟩ | ⟨rfl,lo,up⟩ | ⟨rfl,lo,up⟩
  · exact extraRows_sound extraFour lo up
  · exact extraRows_sound extraFive lo up
  exact extraRows_sound extraSix lo up

theorem expanded {n : ℕ} (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (low : 4 ≤ Y.card) (top : Y.card ≤ 6)
    (height : B.card ≤ 15) (lo : 150 ≤ n) (hi : n ≤ 299)
    (startAt : nextBoard Y.card B.card ≤ n) : F.card ≤ szabo n := by
  by_cases old : firstBoard Y.card B.card ≤ n
  · exact table w r hk low top height lo hi old
  have more : extra Y.card B.card ≤ n := by unfold nextBoard at startAt; omega
  obtain ⟨lt,floorH,one,two⟩ := extraCheck low top hk height (by omega) more hi
  by_cases wide : WorstPoint.Gram.Wide F n Y.card
  · exact of_heavyWide w r low hk floorH (by omega) (by omega) wide one
  exact of_narrow w r low lt floorH (by omega) (by omega) wide two

set_option maxHeartbeats 4000000 in
theorem upper_six_boards (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (low : 4 ≤ Y.card) (top : Y.card ≤ 6)
    (height : B.card ≤ 15) (lo : 294 ≤ n) (hi : n ≤ 299) : F.card ≤ szabo n := by
  apply expanded w r hk low top height (by omega) hi
  refine le_trans ?_ lo
  have bound : 4 ≤ B.card := low.trans hk
  generalize Y.card = k at low top hk ⊢
  generalize B.card = h at height bound hk ⊢
  interval_cases k <;> interval_cases h <;> decide

end
end Conjectures.Erdos272.Middle.SmallHeight
