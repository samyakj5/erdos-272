module

public import LeanNext.ADDepth

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-window.
At the ten remaining height and step patterns on the 94-point board,
retain the cost of short cells whose gcd cannot give a blocked step.
The numerical checks for steps four and five are in ADParityChecks. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADParityChecks
open Finset WorstPoint ReserveGrid PairAggregate
open scoped Classical
noncomputable section

/-- Only an unoccupied step in the recorded range can be a blocker. -/
def white (g k d j : ℕ) : Bool :=
  decide (1 < j ∧ ∀ i ∈ Icc 2 g, ¬ ADDepth.flagged k i → ¬ i ∣ d*j)

theorem white_ok {F : Family} {W : Block} {n g k d j : ℕ} {c : ℤ} {B : Finset ℕ}
    (w : Witness F n c W) (room : g ≤ n) (ho : Witnessed F c B)
    (hb : B ⊆ Icc 2 g) (v : ADDepth.Valid F c g k) (ok : white g k d j = true) :
    1 < j ∧ ¬ Blocked B (d*j) := by
  rw [white,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  rintro ⟨i,hi,dv⟩
  refine ok.2 i (hb hi) ?_ dv
  intro flag
  obtain ⟨lo,top⟩ := mem_Icc.mp (hb hi)
  have occupied := (v.2 i lo top).mp flag
  have unblocked := (mem_filter.mp (ADFront.mixed_live w room ho occupied)).2
  exact unblocked ⟨i,hi,dvd_refl i⟩

def four (h : ℕ) : ℕ :=
  if h = 8 then 3000 else if h = 9 then 2660 else if h = 10 then 2690
  else if h = 11 then 2650 else 2450

def five (h : ℕ) : ℕ :=
  if h = 8 then 2300 else if h = 9 then 2050 else if h = 10 then 1900
  else if h = 11 then 1900 else 1500

def special (h g k : ℕ) : Prop :=
  (h = 8 ∧ g = 10 ∧ k = 480) ∨
  (h = 9 ∧ g = 10 ∧ (k = 256 ∨ k = 384 ∨ k = 512)) ∨
  (h = 10 ∧ g = 10 ∧ (k = 128 ∨ k = 192 ∨ k = 256)) ∨
  (h = 11 ∧ g = 9 ∧ (k = 64 ∨ k = 128)) ∨
  (h = 13 ∧ g = 8 ∧ k = 64)

instance (h g k : ℕ) : Decidable (special h g k) := by
  unfold special
  infer_instance

end
end Conjectures.Erdos272.Middle.ADParityChecks
