module

public import Conjectures.Erdos272.ReduceLayer
public import Conjectures.Erdos272.ReduceMomentSharp
public import Conjectures.Erdos272.RateMoment

/-! Scale the improved second moment with a variable ray error. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Mill
open Holes
variable {a : ℤ} {H r Δ X low τ v u : ℕ} {C : ℕ → ℕ}

def momentPart (Δ : ℕ) : ℕ := min (unit*unit) (2*Δ*unit+18*Δ*Δ)
def square (Δ u t : ℕ) : ℕ :=
  let z := 2*t*u
  momentPart Δ + 2*z*min unit (6*Δ) + z*z

theorem base_moment (ha : Atlas n A a) (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    (∑ x ∈ board n, (exposed n A x).card^2) * unit^2 ≤ momentPart Δ * n^5 := by
  rw [momentPart,min_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · have h := sum_le_sum (s:=board n) (fun x _ => Nat.pow_le_pow_left (exposed_le n A x) 2)
    rw [sum_const,smul_eq_mul,card_board] at h
    nlinarith only [Nat.mul_le_mul_right (unit^2) h]
  have h₁ := Nat.mul_le_mul_right (unit^2) ha.second_sharp
  have h₂ := Nat.mul_le_mul_left (unit*n^3) hu
  have h₃ := Nat.mul_le_mul_left (3*n) (Nat.pow_le_pow_left hu 2)
  nlinarith only [h₁,h₂,h₃]

theorem shifted_moment (ha : Atlas n A a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (he : τ*unit ≤ u*n^2) (t : ℕ) :
    (∑ x ∈ board n, ((exposed n A x).card+2*t*τ)^2)*unit^2 ≤ square Δ u t*n^5 := by
  have h := Nat.mul_le_mul_left (2*t) he
  have h₁ := Nat.mul_le_mul h (total ha hu)
  have h₂ := Nat.mul_le_mul_left n (Nat.pow_le_pow_left h 2)
  simp_rw [add_sq,sum_add_distrib,← sum_mul,← mul_sum,sum_const,smul_eq_mul,card_board]
  unfold square
  nlinarith only [base_moment ha hu,h₁,h₂]

theorem scaled_moment (l : Data n h A G a) (he : ErrorBudget n C τ) (hv : τ*unit ≤ u*n^2)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : k ≤ h) (ht : t < k) :
    4*(k-1-t)^2 * (massSum G t * unit)^2 ≤ square Δ u t * n^5 := by
  have h₀ := he.moment l.good l.inside subset_union_right (fun _ hi => (l.atlas.line hi).ap)
    subset_union_left (fun _ hs => hk.trans (l.big hs)) ht
  have h₁ := (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (weight G k t)) 2).trans h₀
  apply le_trans _ (shifted_moment l.atlas hu hv t)
  rw [show 4*(k-1-t)^2 * (massSum G t * unit)^2 =
    (2*((k-1-t)*massSum G t))^2 * unit^2 by ring]
  exact Nat.mul_le_mul_right _ h₁

end ShortBound.Mill


end
end Conjectures.Erdos272
