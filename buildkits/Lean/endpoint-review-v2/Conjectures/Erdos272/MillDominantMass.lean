module

public import Conjectures.Erdos272.ReduceDominantSupply

/-! An explicit upper bound for the reciprocal sieve on smaller boards. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d n : ℕ}

def massFloor : ℕ → ℕ
  | 0 => 0
  | k+1 => massFloor k + if possiblePrime (k+1) then 100000/(k+1)+1 else 0

theorem massFloor_bound (k : ℕ) :
    100000 * mass k ≤ (massFloor k : ℚ) := by
  induction k with
  | zero =>
    have hs : sieve 0 = ∅ := by ext i; simp [possiblePrime]; omega
    simp [mass,massFloor,hs]
  | succ k ih =>
    rw [mass, sieve, range_add_one, filter_insert]
    rw [mass,sieve] at ih
    rw [massFloor]
    split_ifs with h
    · rw [sum_insert (by simp),mul_add]
      push_cast
      have ht := (div_floor 100000 (show 0 < k+1 by omega)).2
      push_cast at ht
      rw [one_div,← div_eq_mul_inv]
      linarith only [ih,ht]
    simp only [add_zero]
    exact ih

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem massFloor_check : massFloor 2199 ≤ 301000 := by decide +kernel

theorem mass1500 (ht : n ≤ 2199) : mass n ≤ 301/100 := by
  have h1 : mass n ≤ mass 2199 := SieveEstimate.mono (s := sieve n) (t := sieve 2199)
    (fun _ h => mem_sieve.mpr ⟨(mem_sieve.mp h).1.trans ht,(mem_sieve.mp h).2⟩)
  have hb : (massFloor 2199 : ℚ) ≤ 301000 := by exact_mod_cast massFloor_check
  linarith only [h1,hb,massFloor_bound 2199]

end ReserveGrid


end
end Conjectures.Erdos272
