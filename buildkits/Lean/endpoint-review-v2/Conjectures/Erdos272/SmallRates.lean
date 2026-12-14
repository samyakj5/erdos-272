module

public import Conjectures.Erdos272.WideColumn

/-! Integer rates for a partition of the possible steps. All arithmetic rounds outward. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound

/-- Rates are integer upper bounds in millionths. -/
def unit : ℕ := 1000000

def up (a b : ℕ) : ℕ := (a+b-1)/b

theorem up_ge {a b : ℕ} (hb : 0 < b) : a ≤ up a b*b := by
  have h := Nat.mod_add_div (a+b-1) b
  have hh := Nat.mod_lt (a+b-1) hb
  unfold up
  rw [mul_comm]
  omega

theorem up_mul {a b c : ℕ} (hb : 0 < b) (h : a ≤ c*b) : up a b ≤ c := by
  unfold up
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hb,Nat.succ_mul]
  omega

def spanRate (k s Q i : ℕ) : ℕ :=
  min 490000 ((k-2*s-3)*i*unit/Q)

def labelRate (Δ z : ℕ) : ℕ :=
  if 4*Δ*unit + 2*z*z < 2*z*unit then up (2*Δ*unit) z else unit

def firstRate (s E g : ℕ) : ℕ :=
  let C := 6*E+5*s*g
  let B := 2*E+3*s*g
  C + up ((s-1)*(B*B)) (4*C)

def acrossRate (s E g v w : ℕ) : ℕ :=
  2*E+s*g+up ((2*s+2)*((w+s)*v)*unit) 5000

def rate (k s Δ Q i : ℕ) : ℕ :=
  let a := k-2*s-1
  let E := labelRate Δ (spanRate k s Q i)
  let g := up unit a
  let v := (Q+i)/(i*a)
  let w := E*Q/(i*unit)+2
  let r := firstRate s E g
  if i = 0 then r else min r (acrossRate s E g v w)

def running (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => running f i + f i

theorem running_eq (f : ℕ → ℕ) (m : ℕ) : running f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [running]
  | succ i ih => rw [running,ih,sum_range_succ]

def quotient (k s T : ℕ) := T*(k-s-1)

def allowance (k s Δ T : ℕ) : ℕ :=
  let Q := quotient k s T
  if s = 0 then 0 else up (running (rate k s Δ Q) T) Q

def cost (k t Δ T : ℕ) : ℕ :=
  running (fun s => allowance k s Δ T) t

theorem unit_pos : 0 < unit := by decide

theorem mul_cancel {a b c : ℕ} (hc : 0 < c) (h : a*c ≤ b*c) : a ≤ b :=
  Nat.le_of_mul_le_mul_right h hc

end ShortBound

end
end Conjectures.Erdos272
