module

public import Conjectures.Erdos272.ReduceSecond

/-!
The lower-board part of the range audit in large.tex, after the preliminary bound on
the largest avoidance minimum. The rectangles in coverage.tex overlap before exclusions.
Here we give the high calculation priority, then the pair threshold, then the additional
one-anchor calculation. Each remaining triple goes to exactly one geometric list.
-/

@[expose] public section
namespace Conjectures.Erdos272.Middle.ThresholdIndex
open WorstPoint

set_option autoImplicit false
set_option warningAsError true

/-- The indices in this reduction, with k the second minimum and h the first. -/
def Domain (n k h : ℕ) : Prop :=
  22 ≤ n ∧ n ≤ 149 ∧ 7 ≤ k ∧ k ≤ h ∧ h ≤ 1 + n / 2

inductive Route where
  | castle11
  | castle69
  | highV2
  | fixedThreshold
  | additionalThreshold
  | core
  | nine

/-- The value 11 signifies that the test is inactive after removing high h. -/
def pairCut (n : ℕ) : ℕ :=
  if n ≤ 41 then 7 else if n ≤ 65 then 8 else if n ≤ 90 then 9 else 11

def singleCut (n : ℕ) : ℕ :=
  if n ≤ 50 then 8 else if n ≤ 59 then 9 else 11

/-- Half-open arithmetic tests, in the order of the certificate providers. -/
def Panel (n k h : ℕ) : Route → Prop
  | .castle11 => 11 ≤ h ∧ n ≤ 68
  | .castle69 => 11 ≤ h ∧ n = 69
  | .highV2 => 11 ≤ h ∧ 70 ≤ n
  | .fixedThreshold => h ≤ 10 ∧ pairCut n ≤ k
  | .additionalThreshold => h ≤ 10 ∧ k < pairCut n ∧ singleCut n ≤ h
  | .core => h ≤ 10 ∧ k < pairCut n ∧ h < singleCut n ∧ k ≤ 8
  | .nine => h ≤ 10 ∧ k < pairCut n ∧ h < singleCut n ∧ 9 ≤ k

def Assigned (n k h : ℕ) (r : Route) : Prop := Domain n k h ∧ Panel n k h r

variable {n k h : ℕ} {r s : Route}

/-- In the stipulated range the tests are mutually exclusive, including at 69 and 70. -/
theorem disjoint (hr : Assigned n k h r) (hs : Assigned n k h s) : r = s := by
  have ar := hr.2
  have as' := hs.2
  cases r <;> cases s <;> first | rfl | (simp only [Panel] at ar as'; omega)

/-- No traversal of the boards or the height intervals is needed. -/
theorem classify (d : Domain n k h) : ∃! r, Assigned n k h r := by
  have ex : ∃ r, Assigned n k h r := by
    by_cases high : 11 ≤ h
    · by_cases lo : n ≤ 68
      · exact ⟨.castle11, d, high, lo⟩
      by_cases mid : n = 69
      · exact ⟨.castle69, d, high, mid⟩
      exact ⟨.highV2, d, high, by omega⟩
    have small : h ≤ 10 := by omega
    by_cases p : pairCut n ≤ k
    · exact ⟨.fixedThreshold, d, small, p⟩
    have kp : k < pairCut n := by omega
    by_cases a : singleCut n ≤ h
    · exact ⟨.additionalThreshold, d, small, kp, a⟩
    have ha : h < singleCut n := by omega
    by_cases low : k ≤ 8
    · exact ⟨.core, d, small, kp, ha, low⟩
    exact ⟨.nine, d, small, kp, ha, by omega⟩
  obtain ⟨t, ht⟩ := ex
  exact ⟨t, ht, fun _ hs => disjoint hs ht⟩

/-- The pair thresholds use exactly the last three applicable rows of lg:threshold. -/
def PairRow (n L : ℕ) : Prop :=
  (22 ≤ n ∧ n ≤ 41 ∧ L = 7) ∨ (42 ≤ n ∧ n ≤ 65 ∧ L = 8) ∨
    (66 ≤ n ∧ n ≤ 90 ∧ L = 9)

theorem fixed_iff (d : Domain n k h) :
    Assigned n k h .fixedThreshold ↔
      h ≤ 10 ∧ ∃ L, PairRow n L ∧ L ≤ k := by
  constructor
  · intro a
    obtain ⟨small, bound⟩ := a.2
    refine ⟨small, pairCut n, ?_, bound⟩
    unfold PairRow pairCut
    unfold pairCut at bound
    unfold Domain at d
    split_ifs at * <;> omega
  rintro ⟨small, L, row, le⟩
  refine ⟨d, small, ?_⟩
  unfold PairRow at row
  unfold pairCut
  split_ifs <;> omega

/-- The second one-anchor check is also valid below 51. Those entries have already
been assigned to the first check, giving disjoint ranges here. -/
def SingleRow (n L : ℕ) : Prop :=
  (42 ≤ n ∧ n ≤ 50 ∧ L = 8) ∨ (51 ≤ n ∧ n ≤ 59 ∧ L = 9)

theorem additional_iff (d : Domain n k h) :
    Assigned n k h .additionalThreshold ↔
      k = 7 ∧ h ≤ 10 ∧ ∃ L, SingleRow n L ∧ L ≤ h := by
  constructor
  · intro a
    obtain ⟨small, kp, ha⟩ := a.2
    have data : k = 7 ∧ SingleRow n (singleCut n) := by
      unfold Domain at d
      unfold pairCut at kp
      unfold singleCut at ha
      unfold SingleRow singleCut
      split_ifs at * <;> omega
    exact ⟨data.1, small, singleCut n, data.2, ha⟩
  rintro ⟨eq, small, L, row, le⟩
  refine ⟨d, small, ?_, ?_⟩
  · unfold SingleRow at row
    unfold pairCut
    split_ifs <;> omega
  unfold SingleRow at row
  unfold singleCut
  split_ifs <;> omega

/-- The actual core list. In the 60–69 band the first six boards omit k=8. -/
def CoreCell (n k h : ℕ) : Prop :=
  (42 ≤ n ∧ n ≤ 50 ∧ k = 7 ∧ h = 7) ∨
  (51 ≤ n ∧ n ≤ 59 ∧ k = 7 ∧ 7 ≤ h ∧ h ≤ 8) ∨
  (60 ≤ n ∧ n ≤ 65 ∧ k = 7 ∧ 7 ≤ h ∧ h ≤ 10) ∨
  (66 ≤ n ∧ n ≤ 149 ∧ 7 ≤ k ∧ k ≤ 8 ∧ k ≤ h ∧ h ≤ 10)

def NineCell (n k h : ℕ) : Prop :=
  91 ≤ n ∧ n ≤ 149 ∧
    ((k = 9 ∧ h = 9) ∨ (k = 9 ∧ h = 10) ∨ (k = 10 ∧ h = 10))

theorem core_iff : Assigned n k h .core ↔ CoreCell n k h := by
  simp only [Assigned, Domain, Panel, pairCut, singleCut, CoreCell]
  split_ifs <;> omega

theorem nine_iff : Assigned n k h .nine ↔ NineCell n k h := by
  simp only [Assigned, Domain, Panel, pairCut, singleCut, NineCell]
  split_ifs <;> omega

variable {F : Family} {B Y : Block} {c u : ℤ}

/-- The two actual avoiders supply the fixed positions required by lg:threshold. -/
theorem short_pair (w : Witness F n c B) (t : Second F c u Y) (d : Domain n Y.card B.card)
    {L : ℕ} (le : L ≤ Y.card) :
    c ≠ u ∧ ∀ S ∈ F, S.card < L → c ∈ S ∧ u ∈ S := by
  refine ⟨t.diff, ?_⟩
  intro S mem lt
  have below := lt.trans_le le
  constructor
  · by_contra miss
    exact (below.trans_le d.2.2.2.1).not_ge (w.lower S (mem_avoids.mpr ⟨mem, miss⟩))
  by_contra miss
  exact below.not_ge (t.lower S (mem_avoids.mpr ⟨mem, miss⟩))

/-- Transfer from the five mathematical tests to the desired bound. The hypotheses are
local to the supplied witnesses. In particular the two geometric tests need only the
trimmed domains, and the fixed-pair and one-anchor hypotheses are proved at dispatch. -/
theorem of_tests (w : Witness F n c B) (t : Second F c u Y) (d : Domain n Y.card B.card)
    (high : 11 ≤ B.card → F.card ≤ szabo n)
    (fixedTest : ∀ L, PairRow n L → c ≠ u →
      (∀ S ∈ F, S.card < L → c ∈ S ∧ u ∈ S) → F.card ≤ szabo n)
    (singleTest : ∀ L, SingleRow n L → Y.card = 7 → L ≤ B.card → B.card ≤ 10 →
      (∀ S ∈ F, S.card < L → c ∈ S) → F.card ≤ szabo n)
    (coreTest : CoreCell n Y.card B.card → F.card ≤ szabo n)
    (nineTest : NineCell n Y.card B.card → F.card ≤ szabo n) :
    F.card ≤ szabo n := by
  obtain ⟨route, a, _⟩ := classify d
  cases route with
  | castle11 => exact high a.2.1
  | castle69 => exact high a.2.1
  | highV2 => exact high a.2.1
  | fixedThreshold =>
    obtain ⟨_, L, row, le⟩ := (fixed_iff d).mp a
    have hp := short_pair w t d le
    exact fixedTest L row hp.1 hp.2
  | additionalThreshold =>
    obtain ⟨eq, small, L, row, le⟩ := (additional_iff d).mp a
    apply singleTest L row eq le small
    intro S mem lt
    by_contra miss
    exact (lt.trans_le le).not_ge (w.lower S (mem_avoids.mpr ⟨mem, miss⟩))
  | core => exact coreTest (core_iff.mp a)
  | nine => exact nineTest (nine_iff.mp a)

end Conjectures.Erdos272.Middle.ThresholdIndex
