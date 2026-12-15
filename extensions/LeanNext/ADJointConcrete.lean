module

public import LeanNext.ADJointTree

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-budget.
Give the obstruction and direct tests explicit finite decision procedures. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointConcrete
open Finset
open ADDepthCharge (expense limit pay)
open ADLowerCosts (price)
open ADJointTree (cost)
open StarIntervalTable (scan scan_block)
open scoped BigOperators
noncomputable section

variable {n h g k z p : ℕ} {C : ℕ → ℕ → ℕ}

def fits (n g z : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i ∈ Icc 2 g, 23*f i ≤ 10*StarNegative.low n i + z ∧
    ∀ j ∈ Icc (i+1) g, ADThirdReserve.enough n i j z (f i + f j) ∧
      ∀ t ∈ Icc (j+1) g,
        ADThirdReserve.enough n i j z (f i + f j + ∑ d ∈ Icc t g, f d) ∨
          23*(f i + f j + ∑ d ∈ Icc t g, f d) + 10*ADTripleBlock.spill n i j t ≤
            10*(StarNegative.low n i + StarNegative.low n j + StarNegative.low n t) + z

instance (n g z : ℕ) (f : ℕ → ℕ) : Decidable (fits n g z f) := by
  unfold fits
  infer_instance

def triple (f : ℕ → ℕ) (g k n h M : ℕ) : Bool :=
  let e := expense f g k n h
  let z := (limit n h M-e)/5
  ADSharpHigh.test n h (e+5*z) M && decide (fits n g z (pay n h k))

private theorem eqBool {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem same (f : ℕ → ℕ) (g k n h M : ℕ) :
    triple f g k n h M = ADThirdReserve.test f g k n h M := by
  apply eqBool
  simp only [triple,ADThirdReserve.test,Bool.and_eq_true,decide_eq_true_eq]
  exact Iff.rfl

def direct (g k n h : ℕ) := h ≤ 10 ∧ ∃ t ∈ Icc 4 h, ADLowerCount.test g k n h t = true

instance (g k n h : ℕ) : Decidable (direct g k n h) := by unfold direct; infer_instance

def leaf (C : ℕ → ℕ → ℕ) (p n h g k : ℕ) :=
  decide (direct g k n h) ||
    (decide (h ≤ 10 ∧ 7 ≤ g) && triple (cost C p n h) g k n h (price n h))

theorem leaf_eq (C : ℕ → ℕ → ℕ) (p n h : ℕ) :
    leaf C p n h = ADJointTree.leaf C p n h := by
  funext g k
  apply eqBool
  simp only [leaf,ADJointTree.leaf,same,Bool.or_eq_true,decide_eq_true_eq]
  exact Iff.rfl

def row (C : ℕ → ℕ → ℕ) (p n h : ℕ) :=
  ADTree.row (cost C p n h) (leaf C p n h) n h (price n h)

def band (C : ℕ → ℕ → ℕ) (p n low len : ℕ) := scan (fun j => row C p n (low+j)) len

theorem band_ok {low len : ℕ} (ok : band C p n low len = true)
    (hl : low ≤ h) (hu : h < low+len) : ADJointTree.row C p n h = true := by
  have hz := scan_block (f := row C p n) ok hl hu
  rw [row,leaf_eq] at hz
  exact hz

end
end Conjectures.Erdos272.Middle.ADJointConcrete
