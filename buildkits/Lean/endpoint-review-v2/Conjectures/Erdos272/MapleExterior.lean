module

public import Conjectures.Erdos272.CedarSteps

/-! A sharp exterior bound for all values of the ordinary deficit. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Maple
open Holes CloseRows Reach
open scoped Classical
variable {n d s k v b E w₀ H M N i j Δ Q L J t r : ℕ}
variable {a x z : ℤ} {A F G : Family} {Z : Block}

def exteriorCost (Δ : ℕ) :=
  let u := unit*unit-4*Δ*unit
  let x := Reach.iterateRoot u 5 unit
  let y := unit-u/(x+1)
  if y ≤ unit ∧ 4*Δ*unit+y*y ≤ 2*y*unit then y else unit

private theorem cap_outer {o y : ℕ} (ht : o ≤ n)
    (he : o*(2*n-o)*unit ≤ 4*Δ*n^2)
    (hx : 4*Δ*unit+y*y ≤ 2*y*unit) : o*unit ≤ y*n := by
  by_contra! hgt
  have hm := Nat.mul_le_mul_right unit ht
  have hq := Nat.mul_pos (show 0 < o*unit-y*n by omega)
    (show 0 < 2*(n*unit)-o*unit-y*n by omega)
  zify [hgt.le,show o*unit ≤ 2*(n*unit) by omega,
    show y*n ≤ 2*(n*unit)-o*unit by omega] at hq
  zify [show o ≤ 2*n by omega] at he
  zify at hx
  nlinarith only [hq,mul_le_mul_of_nonneg_right he (Int.natCast_nonneg unit),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (n:ℤ))]

theorem outer (h : Atlas n A a) (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    (exterior n A).card * unit ≤ exteriorCost Δ * n := by
  let o := (exterior n A).card
  have ht : o ≤ n := by unfold o; have := h.cut; omega
  have he : o*(2*n-o)*unit ≤ 4*Δ*n^2 := (Nat.mul_le_mul_right unit
    ((Nat.le_add_left ..).trans h.space)).trans hu
  unfold exteriorCost
  dsimp only
  split
  next hh => exact cap_outer ht he hh.2
  exact (Nat.mul_le_mul_right _ ht).trans_eq (mul_comm ..)

def allowance (N M L J Δ : ℕ) :=
  up (2*Δ) L + up ((M/J)*exteriorCost Δ) N

theorem amount (h : Atlas n A a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hL : 0 < L)
    (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (J : ℕ) :
    (∑ j ∈ range (n/J), (Holes.allowed n A (L*(j+1))).card)*unit ≤
      allowance N M L J Δ * n^2 := by
  have ho := Nat.mul_le_mul (show n/J ≤ M/J from Nat.div_le_div_right hM) (outer h hu)
  have h₁ := up_ge (a:=2*Δ) hL
  have h₂ := (up_ge (a:=(M/J)*exteriorCost Δ) (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn)
  have hw : n/J*((exterior n A).card*unit) ≤ up ((M/J)*exteriorCost Δ) N*n^2 := by
    nlinarith only [ho,Nat.mul_le_mul_right n h₂]
  apply mul_cancel hL
  unfold allowance
  nlinarith only [Nat.mul_le_mul_right unit (Slope.levels h L (n/J)),hu,
    Nat.mul_le_mul_right (n^2) h₁,Nat.mul_le_mul_left L hw]


end ShortBound.Maple
end
end Conjectures.Erdos272
