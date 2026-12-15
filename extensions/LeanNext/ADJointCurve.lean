module

public import LeanNext.ADJointLimit

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
After paying the first 14 units of combined deficit at the quadratic
rate for two missing corners, charge each additional unit at 115.
This permits a simultaneous transfer from the longest interval to the
size of one cross class. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointCurve
open Finset
open StarIntervalTable (scan scan_sound)
open UnequalHigh (pairCount)
open scoped BigOperators
noncomputable section

variable {D : ADNarrow.Chart} {N a b m t u v : ℕ}

def fee (i : ℕ) :=
  if i ≤ 14 then 15*((i+1)*(i+1)/4) else 840+115*(i-14)

def loss (a b m : ℕ) :=
  min (fee (a+b-m)) (15*pairCount (min (a+1) (b+1)+1))

def check (D : ADNarrow.Chart) (N m t : ℕ) :=
  scan (fun a => scan (fun b => decide (D.upper a b ≤ t+loss a b m)) (N-a)) N

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem short : ∀ i ∈ range 99, ∀ j ∈ range 99, i ≤ j →
    fee j ≤ 15*((i+1)*(i+1)/4)+115*(j-i) := by
  decide +kernel

theorem loss_le (span : a+b ≤ 98) :
    loss a b m ≤ 15*ADJointLimit.deduction a b (m+v) + 115*v := by
  have q := short (a+b-(m+v)) (mem_range.mpr (by omega))
    (a+b-m) (mem_range.mpr (by omega)) (by omega)
  unfold loss ADJointLimit.deduction
  dsimp only
  omega

private theorem pass {f : ℕ → Bool} (h : ∀ i < u, f i = true) : scan f u = true := by
  induction u with
  | zero => rfl
  | succ i ih =>
    rw [scan,Bool.and_eq_true]
    exact ⟨h i (by omega),ih (fun j hj => h j (by omega))⟩

theorem transfer (ok : check D N m t = true) (width : N ≤ 98) (v : ℕ) :
    ADJointLimit.check D N (m+v) (t+115*v) = true := by
  unfold ADJointLimit.check
  apply pass
  intro a ha
  apply pass
  intro b hb
  have outer := scan_sound ok ha
  have cap := of_decide_eq_true (scan_sound outer hb)
  have cut := loss_le (a := a) (b := b) (m := m) (v := v) (by omega)
  exact decide_eq_true (by omega)

end
end Conjectures.Erdos272.Middle.ADJointCurve
