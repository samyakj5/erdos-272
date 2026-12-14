module

public import Conjectures.Erdos272.TrestleWidth

/-! Scaled arithmetic for the interval projection width. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Trestle
open Holes CloseRows Atoll
open scoped Classical
set_option maxHeartbeats 1200000
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a b c r : ℤ} {A F G : Family} {S T Z V U P Q : Block}

variable {p l m v g : ℕ}

theorem shift_lower {w x y a b z D : ℕ} (hw : x < w) (hb : a ≤ b)
    (hy : a ≤ y) (hx : y ≤ x) (hz : y ≤ z) (hr : z ≤ x)
    (hD : w^2 ≤ v+D) (hh : 2*D+a^2 ≤ x^2+2*a*x)
    (he : D+b^2+(b-a)^2 ≤ 2*b*x)
    (hc : (w-y)^2 < 2*v → 2*z < w+y ∧ v ≤ (w-z)^2+(z-y)^2) :
    z ≤ b := by
  have hw' : y ≤ w := by omega
  have hu : z ≤ w := by omega
  have ht : (w-y)^2 < 2*v := by
    zify [hw'] at hw hD hh hy hx ⊢
    nlinarith only [hD,hh,mul_nonneg (show 0 ≤ (y:ℤ)-a by omega)
      (show 0 ≤ 2*(x:ℤ)-y-a by omega),mul_pos (show 0 < (w:ℤ)-x by omega)
      (show 0 < (w:ℤ)+x+2*y by omega)]
  obtain ⟨hz',hv⟩ := hc ht
  by_contra! hf
  zify [hb,hz,hu] at he hv
  zify at hw hx hy hb hz hr hD hz' hf ⊢
  have hp := mul_pos (show 0 < (z:ℤ)-b by omega) (show 0 < (w:ℤ)+y-z-b by omega)
  have hs := mul_nonneg (show 0 ≤ (b:ℤ) by omega) (show 0 ≤ (w:ℤ)-x by omega)
  rcases le_total y b with h|h
  · nlinarith only [hD,he,hv,hp,hs,mul_nonneg (show 0 ≤ (y:ℤ)-a by omega)
      (show 0 ≤ 2*(b:ℤ)-a-y by omega)]
  nlinarith only [hD,he,hv,hs,mul_nonneg (show 0 ≤ (y:ℤ)-b by omega)
      (show 0 ≤ 2*(z:ℤ)-y-b by omega),sq_nonneg ((b:ℤ)-a),
      mul_pos (show 0 < (z:ℤ)-b by omega) (show 0 < (w:ℤ)-z by omega)]


def iterateB (D W : ℕ) : ℕ → ℕ
  | 0 => D / W
  | i+1 => let t := 2*(W-iterateB D W i); (D+t-1)/t

def bill (Δ α : ℕ) : ℕ :=
  let D := 4*Δ*unit - α*(2*unit-α)
  let W := unit-α
  let b := α+iterateB D W 8
  if 8*Δ*unit+α^2≤unit^2+2*α*unit ∧ 4*Δ*unit+b^2+(b-α)^2≤2*b*unit
  then min (4*Δ) b else 4*Δ

theorem Gap.bill_le (h : Gap n v e g) (hn : 0 < n) (ha : α*n ≤ e*unit)
    (hd : (n+1)^2*unit ≤ 4*v*unit + 4*Δ*n^2) : g*unit ≤ bill Δ α*n := by
  have hu : 0 < unit := by decide
  have h₁ : g*unit ≤ 4*Δ*n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    nlinarith only [hd,Nat.mul_le_mul_right unit h.coarse,Nat.zero_le (g*unit)]
  unfold bill
  dsimp only
  split
  case isFalse => exact h₁
  next hb =>
    rw [min_mul_of_nonneg _ _ n.zero_le]
    refine le_min h₁ ?_
    let b := α+iterateB (4*Δ*unit-α*(2*unit-α)) (unit-α) 8
    have hb' : 4*Δ*unit+b^2+(b-α)^2 ≤ 2*b*unit := hb.2
    have he : e ≤ n := h.low.trans h.small
    refine shift_lower (w:=(n+1)*unit) (x:=n*unit) (a:=α*n) (y:=e*unit)
      (b:=b*n) (v:=4*v*unit^2) (D:=4*Δ*n^2*unit)
      (Nat.mul_lt_mul_of_pos_right (by omega) hu) (Nat.mul_le_mul_right n (Nat.le_add_right ..))
      ha (Nat.mul_le_mul_right unit he) (Nat.mul_le_mul_right unit h.low)
      (Nat.mul_le_mul_right unit h.small) ?_ ?_ ?_ ?_
    · nlinarith only [Nat.mul_le_mul_right unit hd]
    · nlinarith only [Nat.mul_le_mul_right (n^2) hb.1]
    · rw [← Nat.mul_sub_right_distrib]
      nlinarith only [Nat.mul_le_mul_right (n^2) hb']
    rw [← Nat.mul_sub_right_distrib,← Nat.mul_sub_right_distrib,← Nat.mul_sub_right_distrib]
    intro hf
    have hm : (n+1-e)^2 < 8*v := by
      apply Nat.lt_of_mul_lt_mul_right (a:=unit^2)
      nlinarith only [hf]
    obtain ⟨ht,hv⟩ := h.fine hm
    constructor
    · nlinarith only [Nat.mul_lt_mul_of_pos_right ht hu]
    nlinarith only [Nat.mul_le_mul_right (unit^2) hv]

end ShortBound.Trestle
end
end Conjectures.Erdos272
