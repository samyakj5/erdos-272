module

public import Conjectures.Erdos272.CrestInside

/-! An upper bound on missing ordered pairs after accounting for the exterior. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Crest
open Holes
open scoped Classical
variable {n N M α β Δ z k t r m C X Y q b u L : ℕ} {F A G : Family} {a c : ℤ}

def cap (Δ α : ℕ) := up (4*Δ*unit-α*(2*unit-α)) (2*unit)

abbrev GoodArc (C M α β X : ℕ) : Prop :=
  α ≤ β ∧ X+β ≤ unit ∧ M ≤ C ∧
    4*(unit-α)^2+3*X^2 ≤ 8*(unit-α)*X+6*(C-M)*unit

theorem miss (h : Atlas n A a) (hu : deficit n A*unit ≤ 4*Δ*n^2) :
    (n^2-(region A).card^2 + 2*(graph A).card)*unit ≤ 4*Δ*n^2 := by
  apply le_trans _ hu
  apply Nat.mul_le_mul_right
  have h₁ := h.space
  have h₂ := h.cut
  have h₃ := Nat.sub_add_cancel (Nat.pow_le_pow_left h.size 2)
  rw [show 2*n-(exterior n A).card = n+(region A).card by omega] at h₁
  nlinarith only [h₁,h₃,graph_bound A,congrArg (fun t => t*(n+(region A).card)) h₂]

theorem budget (h : Atlas n A a) (hb : Pine.Band n A α β)
    (hu : deficit n A*unit ≤ 4*Δ*n^2) (ha : α ≤ unit) :
    (graph A).card*unit ≤ cap Δ α*n^2 := by
  have hr : (region A).card*unit ≤ (unit-α)*n := by
    rw [Nat.sub_mul]
    apply Nat.le_sub_of_add_le
    nlinarith only [hb.low,congrArg (fun t => t*unit) h.cut]
  have hh : 4*Δ*unit ≤ cap Δ α*(2*unit)+α*(2*unit-α) :=
    Nat.sub_le_iff_le_add.mp (up_ge (by decide : 0 < 2*unit))
  apply mul_cancel (show 0 < 2*unit by decide)
  have he : α*(2*unit-α)+(unit-α)^2=unit^2 := by
    zify [ha,show α ≤ 2*unit by omega]
    ring
  nlinarith only [Nat.mul_le_mul_left unit (miss h hu),Nat.mul_le_mul_right (n^2) hh,
    Nat.pow_le_pow_left hr 2,congrArg (fun t => t*n^2) he,
    congrArg (fun t => t*unit^2) (Nat.sub_add_cancel (Nat.pow_le_pow_left h.size 2))]

theorem tangent (hc : GoodArc C M α β X)
    (h₁ : X*n ≤ r*unit) (h₂ : r*unit ≤ (unit-α)*n)
    (hm : m*unit ≤ M*n^2) :
    4*(r*unit)^2+3*(X*n)^2 ≤
      8*(r*unit)*(X*n)+6*((C*n^2-m*unit)*unit) := by
  obtain ⟨_,_,he,hq⟩ := hc
  have hb : m*unit ≤ C*n^2 := hm.trans (Nat.mul_le_mul_right _ he)
  have h₃ : 2*(X*n) ≤ (unit-α)*n+r*unit := by omega
  zify [hb,he] at hq h₂ h₃ hm ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃),
    mul_le_mul_of_nonneg_right hq (sq_nonneg (n:ℤ)),
    mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg unit)]

end ShortBound.Crest
end
end Conjectures.Erdos272
