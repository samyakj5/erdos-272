module

public import LeanNext.HundredWindow
public import LeanNext.FixedBridge16Top
public import LeanNext.LargeHeightPlaneTable
public import LeanNext.SmallBridgeCurveTest
public import LeanNext.SevenBridgeFee
public import LeanNext.SmallBridgeWindowTest

/-! Independent arithmetic cutoffs for the small, high and large second-minimum
regimes. A point passing this filter is only a necessary index for a counterexample. -/

@[expose] public section
set_option synthInstance.maxSize 1024
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Conjectures.Erdos272.Middle.ReducedMiddle
open Finset WorstPoint MiddlePartition CoverGraph
noncomputable section

variable {n a i k h : ℕ} {F : Family} {B Y : Block} {u : ℤ}

/-- The first two cases keep the previously checked shorter heights. -/
def limit (k h : ℕ) : ℕ :=
  if h ≤ 15 then
    if k = 6 then SmallBridgeTail.start h else SmallBridgeMedium.start k h
  else
    if k = 4 then LargeHeightPlaneTable.four h
    else if k = 5 then LargeHeightPlaneTable.five h
    else LargeHeightPlaneTable.six h

def allowed (n k h : ℕ) : Bool :=
  HundredWindow.allowed n k h && decide
    (k < FixedBridge16.threshold n ∧ (k ≤ 6 → n < limit k h))

theorem required (d : MiddlePartition.Frame n F a i u B Y) (lo : 100 ≤ n)
    (prev : HundredWindow.allowed n Y.card B.card = true)
    (bad : szabo n < F.card) : allowed n Y.card B.card = true := by
  have low := (HundredWindow.box prev).1
  have ord := d.ordered
  refine Bool.and_eq_true_iff.mpr ⟨prev, decide_eq_true ⟨?_,?_⟩⟩
  · exact lt_of_not_ge fun g => bad.not_ge
      (FixedBridge16Top.bound d.first d.second lo d.hi g)
  intro top
  by_contra! start
  apply bad.not_ge
  unfold limit at start
  split at start
  next ht =>
    split at start
    next six => exact SmallBridgeTail.bridge d.first d.second six (by omega) ht start d.hi
    next =>
      have early : 150 ≤ n := by
        have hb : 4 ≤ B.card := low.trans ord
        generalize Y.card = k at low top ord start
        generalize B.card = h at ht hb ord start
        have bottom : 150 ≤ SmallBridgeMedium.start k h := by
          interval_cases k <;> interval_cases h <;> decide
        exact bottom.trans start
      exact SmallBridgeMedium.bridge d.first d.second ord low (by omega) ht early d.hi start
  next ht =>
    apply LargeHeightPlaneTable.bridge d.first d.second d.hi (by omega) d.hUpper
    split at start
    next eq => exact .inl ⟨eq,start⟩
    next =>
      split at start
      next eq => exact .inr (.inl ⟨eq,start⟩)
      next => exact .inr (.inr ⟨by omega,start⟩)

theorem small (low : 4 ≤ k) (hk : k ≤ h) (top : k ≤ 6) :
    limit k h ≤ (if k = 4 then 188 else if k = 5 then 234 else 262) := by
  by_cases ht : h ≤ 15
  · have hb := low.trans hk
    interval_cases k <;> interval_cases h <;> decide
  interval_cases k
  · simp [limit,ht]
    unfold LargeHeightPlaneTable.four LargeHeightSepComplete.four LargeHeightSepTable.four
    split_ifs <;> decide
  · simp [limit,ht]
    unfold LargeHeightPlaneTable.five
    split_ifs <;> decide
  · simp [limit,ht]
    unfold LargeHeightPlaneTable.six
    split_ifs <;> decide

theorem box (pass : allowed n k h = true) :
    4 ≤ k ∧ k ≤ h ∧ k ≤ 15 ∧ h ≤ 36 ∧ (188 ≤ n → 5 ≤ k) ∧
    (234 ≤ n → 6 ≤ k) ∧ (262 ≤ n → 7 ≤ k) := by
  obtain ⟨prev,cut⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨low,ord,_,high⟩ := HundredWindow.box prev
  obtain ⟨cap,before⟩ := of_decide_eq_true cut
  have top := lt_of_lt_of_le cap (show FixedBridge16.threshold n ≤ 16 from min_le_left ..)
  refine ⟨low,ord,by omega,high,?_⟩
  by_cases kt : k ≤ 6
  · have test := lt_of_lt_of_le (before kt) (small low ord kt)
    split_ifs at test <;> omega
  omega

theorem tail (lo : 262 ≤ n) (pass : allowed n k h = true) :
    7 ≤ k ∧ k ≤ 15 ∧ h ≤ 21 ∧ (n < 275 → h ≤ 20) ∧
    (294 ≤ n → h ≤ 15 → 8 ≤ k) := by
  obtain ⟨_,_,top,_,_,_,last⟩ := box pass
  have floorK := last lo
  have prev := (Bool.and_eq_true_iff.mp pass).1
  unfold HundredWindow.allowed at prev
  obtain ⟨_,_,_,_,_,_,critical,_,_,_,short⟩ := of_decide_eq_true prev
  refine ⟨floorK,top,?_,?_,short⟩
  all_goals
    intros
    by_contra! hh
    have floor : LargeHeightLabelTable.floorHeight n ≤ h := by
      unfold LargeHeightLabelTable.floorHeight LargeHeightShortTable.floorHeight
      split_ifs <;> omega
    have mark : k < LargeHeightLabelTable.mark n h :=
      lt_of_lt_of_le (critical floor) (min_le_right ..)
    unfold LargeHeightLabelTable.mark at mark
    split_ifs at mark <;> omega

def Tests (n : ℕ) : Prop :=
  ∀ {G : Family} {b p : ℕ} {v : ℤ} {D Z : Block}, MiddlePartition.Frame n G b p v D Z →
    allowed n Z.card D.card = true → HundredWindow.SizeFloor n Z.card D.card G →
    (294 ≤ n → Z.card = 8 → 10 ≤ D.card) →
    ∀ j, 1 ≤ j → j ≤ 3 → Alternative G Z j → Incidence n G D Z j →
      MainTests n G ((b : ℤ) + 1) v D Z j

theorem reduce (lo : 100 ≤ n) (tests : Tests n) : HundredWindow.Tests n := by
  intro G b p v D Z d r floor j jl ju alt inc
  by_cases bad : szabo n < G.card
  · have height (hn : 294 ≤ n) (hk : Z.card = 8) : 10 ≤ D.card := by
      by_contra! ht
      exact bad.not_ge (SevenBridge.eight_low d.first d.second d.ordered hk (by omega) hn d.hi)
    exact tests d (required d lo r bad) floor height j jl ju alt inc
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
  HundredWindow.indexed lo hi (reduce lo tests)

end
end Conjectures.Erdos272.Middle.ReducedMiddle
