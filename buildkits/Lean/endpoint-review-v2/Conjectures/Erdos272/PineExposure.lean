module

public import Conjectures.Erdos272.Maple

/-! Condition the label profile on the number of positions outside the ordinary region. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Pine
open scoped Classical
open CloseRows Holes Reach
variable {n L i d k s Q Δ lo hi z : ℕ} {A : Family} {a : ℤ}

structure Band (n : ℕ) (A : Family) (lo hi : ℕ) : Prop where
  low : lo*n ≤ (exterior n A).card*unit
  high : (exterior n A).card*unit ≤ hi*n

def roof (Δ lo hi z : ℕ) :=
  if hi < z ∧ lo ≤ unit ∧ lo ≤ hi then
    let m := 4*Δ*unit-lo*(2*unit-lo)
    let c := lo+up m (2*(z-lo))
    if c+z ≤ unit+lo then c else hi+up m (2*(z-hi))
  else unit

private theorem from_low {x y z n a c D : ℤ}
    (hx : a ≤ x) (hz : x < z)
    (h : 2*(y-x)*(z-x)+x*(2*n-x) ≤ D)
    (hc : D ≤ 2*(c-a)*(z-a)+a*(2*n-a))
    (ht : c+z ≤ n+a) : y ≤ c := by
  by_contra! hg
  nlinarith only [h,hc,mul_pos (sub_pos.mpr hg) (sub_pos.mpr hz),
    mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2*n-2*z-2*c+a+x by omega)]

private theorem from_high {x y z n a b c D : ℤ}
    (hx : a ≤ x) (hx' : x ≤ b) (hn : x ≤ n) (hz : b < z)
    (h : 2*(y-x)*(z-x)+x*(2*n-x) ≤ D)
    (hc : D ≤ 2*(c-b)*(z-b)+a*(2*n-a))
    (ht : b ≤ c) : y ≤ c := by
  by_contra! hg
  have hu := mul_lt_mul_of_pos_right (show c-b < y-x by omega) (sub_pos.mpr hz)
  nlinarith only [h,hc,hu,mul_nonneg (show 0 ≤ y-x by omega) (sub_nonneg.mpr hx'),
    mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2*n-a-x by omega)]

set_option maxHeartbeats 600000 in
private theorem numeric {x e m : ℕ} (hn : 0 < n)
    (hl : lo*n ≤ x*unit) (hu : x*unit ≤ hi*n)
    (ht : x ≤ n) (hz : z*n ≤ L*unit)
    (hd : (4*m+x*(2*n-x))*unit ≤ 4*Δ*n^2)
    (he : (e-x)*(L-x) ≤ 2*m) (hb : e ≤ n) :
    e*unit ≤ roof Δ lo hi z*n := by
  unfold roof
  split
  case isFalse => exact (Nat.mul_le_mul_right _ hb).trans_eq (mul_comm ..)
  next h =>
    obtain ⟨hz',hlo,hhi⟩ := h
    have hz₁ := Nat.mul_lt_mul_of_pos_right hz' hn
    have hxL : x ≤ L := Nat.le_of_mul_le_mul_right (by omega : x*unit ≤ L*unit) unit_pos
    have hm : (max e x - x)*(L-x) ≤ 2*m := by
      rw [show max e x - x = e-x by omega]
      exact he
    clear he
    have hw := Nat.mul_le_mul_right unit ht
    have hy : (max e x:ℕ) ≥ x := le_max_right ..
    apply le_trans (Nat.mul_le_mul_right unit (le_max_left e x))
    let u := 4*Δ*unit-lo*(2*unit-lo)
    have hs : 4*Δ*unit ≤ u+lo*(2*unit-lo) := by unfold u; omega
    have hf : 2*((max e x:ℕ)*(unit:ℤ)-x*unit)*(z*n-x*(unit:ℤ))+
        x*(unit:ℤ)*(2*(n*(unit:ℤ))-x*unit) ≤ 4*(Δ:ℤ)*unit*n^2 := by
      have hl' := Nat.mul_le_mul_right (unit^2) hm
      have hu' := Nat.mul_le_mul_right unit hd
      have hq := Nat.mul_le_mul_left ((max e x-x)*unit) hz
      zify [hy,hxL] at hl' hq
      zify [show x ≤ 2*n by omega] at hu'
      push_cast
      nlinarith only [hl',hu',hq]
    have hp (v : ℕ) (hv : v < z) :
        4*(Δ:ℤ)*unit*n^2 ≤
          2*(((v+up u (2*(z-v)):ℕ):ℤ)*n-v*(n:ℤ))*(z*(n:ℤ)-v*(n:ℤ))+
            lo*(n:ℤ)*(2*(n*(unit:ℤ))-lo*(n:ℤ)) := by
      have he := up_ge (a:=u) (by omega : 0 < 2*(z-v))
      zify [hv.le] at he
      have h₀ := hs
      zify [show lo ≤ 2*unit by omega] at h₀
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (n:ℤ)),
        mul_le_mul_of_nonneg_right h₀ (sq_nonneg (n:ℤ))]
    dsimp only
    split
    next hc =>
      have hf' := from_low (a:=(lo:ℤ)*n) (by exact_mod_cast hl)
        (by exact_mod_cast (lt_of_le_of_lt hu hz₁)) hf (hp lo (by omega))
      exact_mod_cast hf' (by push_cast; exact_mod_cast (show (lo+up u (2*(z-lo)))*n+z*n ≤ unit*n+lo*n by
        rw [← add_mul,← add_mul]; exact Nat.mul_le_mul_right _ hc).trans_eq (by rw [mul_comm unit]))
    exact_mod_cast from_high (a:=(lo:ℤ)*n) (b:=(hi:ℤ)*n) (by exact_mod_cast hl)
      (by exact_mod_cast hu) (by exact_mod_cast hw) (by exact_mod_cast hz₁) hf (hp hi hz')
      (by exact_mod_cast Nat.mul_le_mul_right n (Nat.le_add_right hi (up u (2*(z-hi)))))

theorem label_roof (h : Atlas n A a) (hn : 150 ≤ n) (hb : Band n A lo hi)
    (hz : z*n ≤ L*unit) (hu : deficit n A*unit ≤ 4*Δ*n^2) :
    (Holes.allowed n A L).card * unit ≤ roof Δ lo hi z*n := by
  exact numeric (by omega) hb.low hb.high (by have := h.cut; omega) hz
    ((Nat.mul_le_mul_right unit h.space).trans hu) (Holes.links n A L)
    ((card_le_card (filter_subset ..)).trans_eq (card_board n))

end ShortBound.Pine
end
end Conjectures.Erdos272
