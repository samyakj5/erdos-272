module

public import Conjectures.Erdos272.SmallRates

/-! Round down the length of the omitted tails, then round up the number of possible labels. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound

open Holes CloseRows
variable {a : ℤ} {Q i Δ L z₀ : ℕ}

theorem span_lower (hn : 5000 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d) :
    spanRate k s Q i * n ≤ unit * min ((k-2*s-3)*d) (n/2) := by
  let u := k-2*s-3
  have h₁ : spanRate k s Q i * Q ≤ u*i*unit :=
    (Nat.mul_le_mul_right Q (min_le_right ..)).trans (Nat.div_mul_le_self _ Q)
  have h₂ : spanRate k s Q i * n ≤ unit * (u*d) := by
    apply mul_cancel hq
    nlinarith only [Nat.mul_le_mul_right n h₁, Nat.mul_le_mul_left (u*unit) hi]
  have h₃ : spanRate k s Q i * n ≤ unit * (n/2) := by
    have h₄ : spanRate k s Q i ≤ 490000 := min_le_left ..
    apply (Nat.mul_le_mul_right n h₄).trans
    unfold unit
    omega
  rcases le_total (u*d) (n/2) with he|he
  · rwa [min_eq_left he]
  rwa [min_eq_right he]

private theorem monotone {x y z : ℕ} (h₁ : x ≤ y) (h₂ : 2*y ≤ z) :
    2*x*z + 2*y*y ≤ 2*y*z+2*x*x := by
  zify at h₁ h₂ ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁)
    (sub_nonneg.mpr (show (x:ℤ)+y ≤ z by omega))]

private theorem threshold {D z : ℕ} (hn : 0 < n) (hu : D*unit ≤ 4*Δ*n^2)
    (hz : z*n ≤ unit * L) (hl : 2*L ≤ n)
    (hp : 4*Δ*unit+2*z*z < 2*z*unit) :
    D+2*L*L < 2*L*n := by
  have he := monotone (z:=unit*n) hz (by nlinarith only [Nat.mul_le_mul_left unit hl])
  have hu' := Nat.mul_le_mul_right unit hu
  have hp' := Nat.mul_lt_mul_of_pos_right hp (show 0 < n^2 by positivity)
  apply Nat.lt_of_mul_lt_mul_right (a:=unit^2)
  nlinarith only [he,hu',hp']

private theorem degree_ratio {D e z : ℕ} (hn : 0 < n) (hu : D*unit ≤ 4*Δ*n^2)
    (hz : z*n ≤ unit * L) (he : 2*L*e ≤ D) (hp : 0 < z) :
    e*unit ≤ up (2*Δ*unit) z*n := by
  have h₀ := up_ge (a:=2*Δ*unit) hp
  apply mul_cancel (show 0 < 2*z*n by positivity)
  nlinarith only [Nat.mul_le_mul_right (2*e) hz,Nat.mul_le_mul_right unit he,hu,
    Nat.mul_le_mul_right (2*n^2) h₀]

theorem labels (h : Atlas n A a) (hn : 5000 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    (Holes.allowed n A ((k-2*s-3)*d)).card*unit ≤ labelRate Δ (spanRate k s Q i)*n := by
  unfold labelRate
  split
  next hp =>
    let L := min ((k-2*s-3)*d) (n/2)
    have hh : 2*L ≤ n := by have : L ≤ n/2 := min_le_right ..; omega
    have hz := span_lower (k:=k) (s:=s) hn hq hi
    have hp' : 0 < spanRate k s Q i := by
      by_contra! ht
      rw [show spanRate k s Q i = 0 by omega] at hp
      simp at hp
    have ht := threshold (by omega) hu hz hh hp
    have he := h.allowed_bound (L:=L) (by omega) ht
    have hs : Holes.allowed n A ((k-2*s-3)*d) ⊆ Holes.allowed n A L := by
      intro x hx
      obtain ⟨hx,hy⟩ := Holes.mem_allowed.mp hx
      exact Holes.mem_allowed.mpr ⟨hx,(min_le_left ..).trans hy⟩
    exact (Nat.mul_le_mul_right unit (card_le_card hs)).trans
      (degree_ratio (by omega) hu hz he hp')
  have hs := (card_le_card (show Holes.allowed n A ((k-2*s-3)*d) ⊆ board n from
    filter_subset ..)).trans_eq (card_board n)
  rw [mul_comm unit n]
  exact Nat.mul_le_mul_right unit hs

end ShortBound

end
end Conjectures.Erdos272
