module

public import LeanNext.TripleInnerPair
public import LeanNext.TripleReserve

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal. The two central
pairs have gaps a and b. Small gaps exclude many steps in the inner
rectangle. For large gaps the short ordinary intervals cannot occur.
When the smaller gap is four, at most two intervals of width four can
occur, so we charge one additional missing cell. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleAdjust
open Finset WorstPoint TripleInnerPair
open scoped Classical BigOperators

variable {n a b : ℕ}

def charge (m : ℕ) : ℕ := if m = 4 then 11 else m*(m+1)/2

def Estimate (n : ℕ) : Prop :=
  ∀ a ∈ Icc 1 (n-25), ∀ b ∈ Icc 1 (n-25),
    22 ≤ charge (min 7 (min a b)) + loss n a b 2 + loss n a b 3 + loss n a b 4

instance (n : ℕ) : Decidable (Estimate n) := by
  unfold Estimate
  infer_instance

section
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem ok58 : Estimate 58 := by decide +kernel
theorem ok59 : Estimate 59 := by decide +kernel
theorem ok61 : Estimate 61 := by decide +kernel

def weight58 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 19 else
  if d = 6 then 0 else
  if d = 7 then 63 else
  if d = 8 then 40 else
  if d = 9 then 109 else
  if d = 10 then 78 else
  if d = 11 then 150 else
  if d = 12 then 210 else
  if d = 14 then 38 else
  if d = 18 then 73 else
  if d = 24 then 0 else
  240

theorem paid58 : TripleReserve.pass 58 4 (2*58+7) 240 1200 weight58 := by decide +kernel

def weight59 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1 else
  if d = 6 then 0 else
  if d = 7 then 3 else
  if d = 8 then 2 else
  if d = 9 then 5 else
  if d = 10 then 4 else
  if d = 11 then 8 else
  if d = 12 then 10 else
  if d = 14 then 2 else
  if d = 18 then 4 else
  if d = 24 then 0 else
  12

theorem paid59 : TripleReserve.pass 59 4 (2*59+7) 12 64 weight59 := by decide +kernel

def weight61 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 48 else
  if d = 6 then 0 else
  if d = 7 then 202 else
  if d = 8 then 200 else
  if d = 9 then 349 else
  if d = 10 then 133 else
  if d = 12 then 340 else
  if d = 14 then 121 else
  if d = 18 then 233 else
  if d = 24 then 0 else
  if d = 30 then 352 else
  480

theorem paid61 : TripleReserve.pass 61 4 (2*61+7) 480 3840 weight61 := by decide +kernel

end
end Conjectures.Erdos272.Middle.TripleAdjust
