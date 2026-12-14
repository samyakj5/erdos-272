module

public import Conjectures.Erdos272.Sleet

/-! Natural-number operations for the finite certificates. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Spark
open Atoll (suitable secured eligible)
def low (x y : ℕ) := Nat.sub x (Nat.sub x y)
def high (x y : ℕ) := Nat.add x (Nat.sub y x)
def sm (f : ℕ → ℕ) : ℕ → ℕ := Nat.rec 0 (fun i w => Nat.add w (f i))
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " <ₙ " => Nat.blt
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
def ceilD (x y : ℕ) := (x+ₙy-ₙ1)/ₙy


theorem choose {α : Type} (b : Bool) (x y : α) : cond b x y = if b = true then x else y := by
  cases b <;> rfl

theorem low_eq (x y : ℕ) : low x y = min x y := by
  change x - (x-y) = min x y
  omega

theorem high_eq (x y : ℕ) : high x y = max x y := by
  change x + (y-x) = max x y
  omega

theorem sm_eq (f : ℕ → ℕ) (n : ℕ) : sm f n = running f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [running,← ih]
    rfl

theorem ceilD_eq (x y : ℕ) : ceilD x y = up x y := rfl

end ShortBound.Spark
end
end Conjectures.Erdos272
