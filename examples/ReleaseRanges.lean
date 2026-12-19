import Std

/- The two propositions in Section 6 may overlap. This file checks the
   complement of their union and the split at second minimum three.
   It does not assume that either proposition bounds a family. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Conjectures.Erdos272.Middle.ReleaseRanges

/-- Proposition lg:high, with the five columns written separately. -/
def High (n k h : Nat) : Prop :=
  (22 ≤ n ∧ n ≤ 69 ∧ 5 ≤ k ∧ 11 ≤ h) ∨
  (70 ≤ n ∧ n ≤ 149 ∧ 4 ≤ k ∧ 11 ≤ h) ∨
  (150 ≤ n ∧ n ≤ 209 ∧ 4 ≤ k ∧ 12 ≤ h) ∨
  (210 ≤ n ∧ n ≤ 257 ∧ 4 ≤ k ∧ 13 ≤ h) ∨
  (258 ≤ n ∧ n ≤ 299 ∧ 4 ≤ k ∧ 16 ≤ h)

/-- The four alternatives of Proposition lg:seven. -/
def Large (n k h : Nat) : Prop :=
  7 ≤ k ∨ (5 ≤ k ∧ 12 ≤ h) ∨ (150 ≤ n ∧ 5 ≤ k) ∨
    (150 ≤ n ∧ n ≤ 181 ∧ k = 4)

/-- The five size-four rows in Section 9. -/
def Four (n k h : Nat) : Prop :=
  k = 4 ∧
    ((22 ≤ n ∧ n ≤ 69 ∧ h ≤ 1 + n/2) ∨
     (70 ≤ n ∧ n ≤ 149 ∧ h ≤ 10) ∨
     (182 ≤ n ∧ n ≤ 209 ∧ h ≤ 11) ∨
     (210 ≤ n ∧ n ≤ 257 ∧ h ≤ 12) ∨
     (258 ≤ n ∧ n ≤ 299 ∧ h ≤ 15))

/-- Local comparisons, Appendix B and Appendix A, in board order. -/
def FiveSix (n k h : Nat) : Prop :=
  (k = 5 ∨ k = 6) ∧ h ≤ 10 ∧
    ((22 ≤ n ∧ n ≤ 59) ∨ (60 ≤ n ∧ n ≤ 79) ∨ (80 ≤ n ∧ n ≤ 149))

/-- The equal case and the four unequal rows in Section 9. -/
def Three (n h : Nat) : Prop :=
  h = 3 ∨ (22 ≤ n ∧ n ≤ 51 ∧ 4 ≤ h) ∨
  (52 ≤ n ∧ n ≤ 91 ∧ 4 ≤ h ∧ h ≤ 20) ∨
  (52 ≤ n ∧ n ≤ 91 ∧ 21 ≤ h) ∨ (92 ≤ n ∧ n ≤ 299 ∧ 4 ≤ h)

theorem triples {n h : Nat} (lo : 22 ≤ n) (hi : n ≤ 299) (low : 3 ≤ h) :
    Three n h := by
  unfold Three
  omega

/-- On the admissible domain the residual rows are exactly the complement.
    In particular the whole interval 150 through 181 is excluded at k = 4. -/
theorem complement {n k h : Nat} (lo : 22 ≤ n) (hi : n ≤ 299) (low : 4 ≤ k)
    (cap : h ≤ 1 + n/2) :
    (¬ (High n k h ∨ Large n k h)) ↔ (Four n k h ∨ FiveSix n k h) := by
  unfold High Large Four FiveSix
  constructor <;> intro hyp <;> omega

end Conjectures.Erdos272.Middle.ReleaseRanges
