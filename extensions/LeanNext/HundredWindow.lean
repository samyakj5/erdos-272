module

public import LeanNext.HundredReduction
public import LeanNext.FixedBridge17
public import LeanNext.LargeHeightLabelFastComplete
public import LeanNext.SmallBridgeAll
public import LeanNext.LargeHeightColumns
public import LeanNext.SevenBridgeThreshold
public import LeanNext.SevenBridgeSeven

/-!
A finite index for the remaining obligations at 100 through 299.
Every test is applied under the frame hypotheses. A positive Boolean
only identifies an index left by the tests. It asserts no existence.
-/

@[expose] public section
set_option synthInstance.maxSize 1024
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HundredWindow
open Finset WorstPoint MiddlePartition CoverGraph

variable {n a i k h : ℕ} {F : Family} {B Y : Block} {u : ℤ}

/-- Necessary size conditions, with inequalities kept in the same
direction as the corresponding one-sided estimates. -/
def allowed (n k h : ℕ) : Bool :=
  decide (4 ≤ k ∧ k ≤ h ∧ k < FixedBridge17.threshold n ∧
    h < LargeHeightLabelFastComplete.limit k ∧
    (150 ≤ n → k ≤ 6 → h ≤ 15 → n < SmallHeight.nextBoard k h) ∧
    (LargeHeightShortTable.floorHeight n ≤ h →
        k < LargeHeightPrimeTable.threshold n h) ∧
    (LargeHeightLabelTable.floorHeight n ≤ h →
        k < LargeHeightLabelFastComplete.threshold n h) ∧
    (16 ≤ h → h ≤ 27 → k = 4 → n < LargeHeightColumns.start h) ∧
    (220 ≤ n → 16 ≤ h → h ≤ 27 → k = 5 → n < SmallBridgeColumns.five h) ∧
    (290 ≤ n → 16 ≤ h → h ≤ 27 → 7 ≤ k) ∧
    (294 ≤ n → h ≤ 15 → 8 ≤ k))

theorem required (d : MiddlePartition.Frame n F a i u B Y) (lo : 100 ≤ n)
    (r : HundredReduction.Remaining n Y.card B.card) (bad : szabo n < F.card) :
    allowed n Y.card B.card = true := by
  unfold allowed
  apply decide_eq_true
  have low := r.low
  refine ⟨low,r.ordered,?_,?_,r.small,?_,?_,?_,?_,?_,?_⟩
  · exact lt_of_not_ge fun g => bad.not_ge
      (FixedBridge17.bound d.first d.second lo d.hi g)
  · exact lt_of_not_ge fun g => bad.not_ge
      (LargeHeightLabelFastComplete.uniform d.first d.second lo d.hi low g d.hUpper)
  · intro hh
    exact lt_of_not_ge fun g => bad.not_ge
      (LargeHeightFastComplete.bound d.first d.second lo d.hi hh g d.hUpper)
  · intro hh
    exact lt_of_not_ge fun g => bad.not_ge
      (LargeHeightLabelFastComplete.bound d.first d.second lo d.hi hh g d.hUpper)
  · intro hm ht eq
    by_contra! start
    by_cases above : 220 ≤ n
    · exact bad.not_ge (SmallBridgeColumns.bridge d.first d.second above d.hi hm ht (.inl eq))
    exact bad.not_ge (LargeHeightColumns.bound d.first d.second start (by omega) eq hm ht)
  · intro start hm ht eq
    exact lt_of_not_ge fun g => bad.not_ge
      (SmallBridgeColumns.bridge d.first d.second start d.hi hm ht (.inr (.inl ⟨eq,g⟩)))
  · intro start hm ht
    by_contra! small
    exact bad.not_ge (SmallBridgeColumns.uniform d.first d.second start d.hi hm ht low
      (by omega))
  · intro start ht
    have lower := r.last start ht
    by_contra! small
    exact bad.not_ge (SevenBridge.seven d.first d.second d.ordered (by omega) ht start d.hi)

theorem box (pass : allowed n k h = true) :
    4 ≤ k ∧ k ≤ h ∧ k ≤ 16 ∧ h ≤ 36 := by
  unfold allowed at pass
  have terms := of_decide_eq_true pass
  have low := terms.1
  have ord := terms.2.1
  have pair := terms.2.2.1
  have high := terms.2.2.2.1
  unfold FixedBridge17.threshold at pair
  unfold LargeHeightLabelFastComplete.limit at high
  split_ifs at high <;> omega

theorem tail (lo : 294 ≤ n) (pass : allowed n k h = true) :
    7 ≤ k ∧ k ≤ 16 ∧ h ≤ 21 ∧ (h ≤ 15 → 8 ≤ k) := by
  obtain ⟨low,_,top,_⟩ := box pass
  unfold allowed at pass
  have terms := of_decide_eq_true pass
  obtain ⟨_,_,_,_,_,_,critical,_,_,mid,small⟩ := terms
  have short := small lo
  have height (hh : 22 ≤ h) : k <
      (if 23 ≤ h then 4 else if 22 ≤ h then 6 else 9) := by
    have floor : LargeHeightLabelTable.floorHeight n ≤ h := by
      unfold LargeHeightLabelTable.floorHeight LargeHeightShortTable.floorHeight
      split_ifs <;> omega
    have mark : k < LargeHeightLabelTable.mark n h :=
      lt_of_lt_of_le (critical floor) (min_le_right ..)
    simp only [LargeHeightLabelTable.mark, ite_eq_right (show ¬n < 114 by omega),
      ite_eq_right (show ¬n < 140 by omega),
      ite_eq_right (show ¬n < 160 by omega),
      ite_eq_right (show ¬n < 175 by omega),
      ite_eq_right (show ¬n < 200 by omega),
      ite_eq_right (show ¬n < 225 by omega),
      ite_eq_right (show ¬n < 250 by omega),
      ite_eq_right (show ¬n < 275 by omega)] at mark
    exact mark
  have m := mid (by omega)
  by_cases big : 22 ≤ h
  · have f := height big
    split_ifs at f <;> omega
  exact ⟨by omega,top,by omega,short⟩

/-- Any short member excludes a separate part of the remaining range. -/
def SizeFloor (n k h : ℕ) (G : Family) : Prop :=
  294 ≤ n → h ≤ 15 → 8 ≤ k → k ≤ 14 →
    ∀ S ∈ G, SevenBridge.cutoff k h < S.card

def Tests (n : ℕ) : Prop :=
  ∀ {G : Family} {b p : ℕ} {v : ℤ} {D Z : Block}, MiddlePartition.Frame n G b p v D Z →
    allowed n Z.card D.card = true → SizeFloor n Z.card D.card G →
    ∀ j, 1 ≤ j → j ≤ 3 → Alternative G Z j → Incidence n G D Z j →
      MainTests n G ((b : ℤ) + 1) v D Z j

theorem reduce (lo : 100 ≤ n) (tests : Tests n) : HundredReduction.Tests n := by
  intro G b p v D Z d r j jl ju alt inc
  by_cases bad : szabo n < G.card
  · have floor : SizeFloor n Z.card D.card G := by
      intro hn ht hk cap S hs
      exact lt_of_not_ge fun g => bad.not_ge
        (SevenBridge.short d.first d.second d.ordered hk cap ht hn d.hi hs g)
    exact tests d (required d lo r bad) floor j jl ju alt inc
  have h := le_of_not_gt bad
  exact ⟨fun _ _ _ => h, fun _ _ _ _ _ _ _ => h, fun _ _ => h,
    fun _ _ _ _ _ _ => h, fun low => by omega, fun _ low => by omega,
    fun low => by omega, fun _ low => by omega, fun _ _ _ _ _ => h⟩

theorem indexed (lo : 100 ≤ n) (hi : n ≤ 299) (tests : Tests n) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) :=
  HundredReduction.indexed lo hi (reduce lo tests)

end Conjectures.Erdos272.Middle.HundredWindow
