module

public import LeanNext.TripleTariff

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal, eq:pairs-fee.
Integer coefficients for steps above six. Each of zero, one, or two
short contacts removed gives a different required saving. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleTinyNumbers
open Finset WorstPoint TripleEnd
open TripleWeighted (admissible saved)
open TripleTolls (Large)
open scoped Classical BigOperators

variable {F : Family} {W : Block} {n j L : ℕ} {c : ℤ} {P : Pool} {f : ℕ → ℕ}

def baseCharge (n : ℕ) :=
  if n = 52 then 132 else if n = 53 then 134 else if n = 54 then 115 else
  if n = 55 then 131 else if n = 56 then 120 else 135

def request (n j : ℕ) := baseCharge n - (if n = 52 then 4*j else 5*j)

theorem small (n j : ℕ) : request n j ≤ 135 := by
  unfold request baseCharge
  split_ifs <;> omega

def GoodWeights (n L : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ d ∈ Icc 1 6, f d = 0) ∧ admissible n 100000 L f ∧
  ∀ i ∈ Icc 0 2, 100000*(apCost n + (7*n-25)) + (7-i)*L <
    100000*((n*(n-1))/2+2+(n-1)/4+request n i) + saved n f

instance (n L : ℕ) (f : ℕ → ℕ) : Decidable (GoodWeights n L f) := by
  unfold GoodWeights admissible
  infer_instance

private theorem apply_weights (w : Witness F n c W) (hn : 52 ≤ n)
    (hj : j ≤ 2) (count : P.card ≤ 7-j) (hit : Large F P)
    (hc : TripleReserve.Combined n F 6 (request n j)) (ok : GoodWeights n L f) :
    F.card ≤ szabo n :=
  TripleTariff.from_test (m := 100000) (f := f) (L := L) w (by omega) count hit hc
    ⟨ok.1,ok.2.1,ok.2.2 j (mem_Icc.mpr ⟨Nat.zero_le _,hj⟩)⟩

section
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private def rate52 (d : ℕ) : ℕ :=
  if d ≤ 6 then 0 else
  if d = 7 then 28571 else
  if d = 8 then 14286 else
  if d = 9 then 53571 else
  if d = 10 then 53571 else
  if d = 11 then 85714 else
  if d = 12 then 85714 else
  if d = 14 then 28571 else
  if d = 22 then 85714 else
  if d = 24 then 0 else
  100000

private theorem ok52 : GoodWeights 52 428574 rate52 := by decide +kernel

private def rate53 (d : ℕ) : ℕ :=
  if d ≤ 6 then 0 else
  if d = 7 then 33333 else
  if d = 8 then 22222 else
  if d = 9 then 62500 else
  if d = 10 then 62500 else
  if d = 12 then 91667 else
  if d = 14 then 33333 else
  if d = 24 then 0 else
  100000

private theorem ok53 : GoodWeights 53 500000 rate53 := by decide +kernel

private theorem ok54 : GoodWeights 54 500000 rate53 := by decide +kernel

private def rate55 (d : ℕ) : ℕ :=
  if d ≤ 6 then 0 else
  if d = 7 then 33333 else
  if d = 8 then 22222 else
  if d = 9 then 45455 else
  if d = 10 then 62500 else
  if d = 12 then 91667 else
  if d = 14 then 33333 else
  if d = 18 then 30303 else
  if d = 24 then 0 else
  100000

private theorem ok55 : GoodWeights 55 500005 rate55 := by decide +kernel

private def rate56 (d : ℕ) : ℕ :=
  if d ≤ 6 then 0 else
  if d = 7 then 33333 else
  if d = 8 then 22222 else
  if d = 9 then 45455 else
  if d = 10 then 62500 else
  if d = 11 then 62500 else
  if d = 12 then 91667 else
  if d = 14 then 33333 else
  if d = 18 then 30303 else
  if d = 24 then 0 else
  100000

private theorem ok56 : GoodWeights 56 500005 rate56 := by decide +kernel

private def rate57 (d : ℕ) : ℕ :=
  if d ≤ 6 then 0 else
  if d = 7 then 26316 else
  if d = 8 then 16667 else
  if d = 9 then 45455 else
  if d = 10 then 62500 else
  if d = 11 then 62500 else
  if d = 12 then 87500 else
  if d = 14 then 15789 else
  if d = 18 then 30303 else
  if d = 24 then 0 else
  100000

private theorem ok57 : GoodWeights 57 500005 rate57 := by decide +kernel

end

theorem finish (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (hj : j ≤ 2) (count : P.card ≤ 7-j) (hit : Large F P)
    (hc : TripleReserve.Combined n F 6 (request n j)) : F.card ≤ szabo n := by
  have values : n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 := by omega
  rcases values with rfl|rfl|rfl|rfl|rfl|rfl
  · exact apply_weights w hn hj count hit hc ok52
  · exact apply_weights w hn hj count hit hc ok53
  · exact apply_weights w hn hj count hit hc ok54
  · exact apply_weights w hn hj count hit hc ok55
  · exact apply_weights w hn hj count hit hc ok56
  · exact apply_weights w hn hj count hit hc ok57

end Conjectures.Erdos272.Middle.TripleTinyNumbers
