module

public import Conjectures.Erdos272.ReserveGridExCount

/-! Integer comparison for the short list of possible blocker sets. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {B : Finset ℕ} {n i j k : ℕ}

def denom : ℕ := 27720
def unit (d : ℕ) : ℕ := denom / d
def multiples (i : ℕ) : Finset ℕ := (Icc 1 12).filter fun d => i ∣ d
def income (B : Finset ℕ) : ℕ := 40 * ∑ i ∈ B, (unit i)^2
def regularMass (B : Finset ℕ) : ℕ := ∑ i ∈ B, ∑ d ∈ multiples i, (unit d)^2
def gapMass (B : Finset ℕ) : ℕ := ∑ i ∈ B, ∑ d ∈ multiples i, unit d
def overlapMass (B : Finset ℕ) : ℕ :=
  ∑ j ∈ B, ∑ i ∈ before B j, (unit (i*j))^2
def tripleMass (B : Finset ℕ) : ℕ :=
  ∑ k ∈ B, ∑ j ∈ before B k, ∑ i ∈ before B j, unit (i*k) * unit (j*k)
def expense (B : Finset ℕ) : ℕ :=
  21 * regularMass B + 40 * overlapMass B + 80 * tripleMass B
def linearMass (B : Finset ℕ) : ℕ :=
  84 * gapMass B + 200 * ∑ i ∈ B, unit i
def GoodTable (B : Finset ℕ) : Prop :=
  (∀ i ∈ B, ∀ j ∈ B, i ≠ j → Nat.Coprime i j) →
    550 * expense B + denom * linearMass B ≤ 550 * income B

instance (B : Finset ℕ) : Decidable (GoodTable B) := by unfold GoodTable; infer_instance

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2000 in
theorem table_check : ∀ B ∈ choices.powerset, GoodTable B := by decide

theorem Allowed.compare (h : Allowed B) (hn : 550 ≤ n) :
    n * expense B + denom * linearMass B ≤ n * income B := by
  have h0 := table_check B (mem_powerset.mpr h.small) h.coprime
  have h1 : expense B ≤ income B := by omega
  have h2 := Nat.mul_le_mul_left (n-550) h1
  rw [Nat.sub_mul,Nat.sub_mul] at h2
  have h3 := Nat.mul_le_mul_right (income B) hn
  have h4 := Nat.mul_le_mul_right (expense B) hn
  omega

theorem choice_factor : ∀ i ∈ choices, i ∣ denom := by decide

theorem small_factor : ∀ d ∈ Icc 1 12, d ∣ denom := by decide

theorem unit_mul (h : i ∣ denom) : unit i * i = denom :=
  Nat.div_mul_cancel h

end ReserveGrid

end
end Conjectures.Erdos272
