module

public import Conjectures.Erdos272.SparkLabel

/-! Count the overlap of the two rectangles by the product of the numbers of
interior labels on their two sides. Use the degree sum to select the small
root. The integer square-root approximation is checked before it is used. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.CoastReach
open Holes
variable {n L x y z t lo hi Δ p D : ℕ} {A : Family} {a : ℤ}

theorem small_root (hp : 0 < p) (h₁ : x*p ≤ D) (h₂ : 2*x*p ≤ D+x^2)
    (h₃ : D+y^2 ≤ p^2) : x+y ≤ p := by
  have hx : x ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ hp
    nlinarith only [h₁,h₃]
  by_contra! h
  have hy : p-x < y := by omega
  have hv := Nat.mul_self_lt_mul_self hy
  zify [hx] at hv h₂ h₃
  nlinarith only [hv,h₂,h₃]

theorem interior (h : Atlas n A a) (hz : hi < z) (hb : Pine.Band n A lo hi)
    (ht : z*n ≤ L*unit) (hu : deficit n A*unit ≤ 4*Δ*n^2) (hn : 0 < n)
    (hr : 4*Δ*unit-lo*(2*unit-lo)+y^2 ≤ (2*(z-hi))^2) :
    (Holes.allowed n A L).card*unit ≤ (hi+(2*(z-hi)-y))*n := by
  let S := Holes.allowed n A L ∩ region A
  let E := (exterior n A).card
  let t := L-E
  let p := 2*(z-hi)
  let D := 4*Δ*unit-lo*(2*unit-lo)
  have ht' (w : ℤ) (hw : w ∈ S) : t ≤ (degreeSet A w).card := by
    have hh := (mem_allowed.mp (mem_inter.mp hw).1).2.trans (Holes.miss n A w)
    exact Nat.sub_le_iff_le_add.mpr hh
  have hs : (Holes.allowed n A L).card ≤ S.card+E := by
    apply count_union
    intro w hw
    by_cases he : w ∈ region A
    · exact .inl (mem_inter.mpr ⟨hw,he⟩)
    exact .inr (mem_sdiff.mpr ⟨(mem_allowed.mp hw).1,he⟩)
  have hq : S.card*t ≤ 2*(Holes.holes A).card := by
    simpa using (sum_le_sum ht').trans ((sum_le_sum_of_subset
      (show S ⊆ region A from inter_subset_right)).trans (degree_sum A))
  have hf := (h.rectangles inter_subset_right ht').2
  have hv := AtollReach.occupied hn hb.low (by have := h.cut; omega)
      ((Nat.mul_le_mul_right unit h.space).trans hu)
  have hp : p*n ≤ 2*t*unit := by
    have he : E*unit ≤ hi*n := hb.high
    unfold p t
    rw [mul_assoc _ _ n,Nat.sub_mul,mul_assoc _ _ unit,Nat.sub_mul]
    omega
  have h₁ : S.card*unit*(p*n) ≤ D*n^2 := by
    unfold D
    nlinarith only [hv,Nat.mul_le_mul_left (S.card*unit) hp,Nat.mul_le_mul_right (2*unit^2) hq]
  have h₂ : 2*(S.card*unit)*(p*n) ≤ D*n^2+(S.card*unit)^2 := by
    unfold D
    nlinarith only [hv,Nat.mul_le_mul_left (2*S.card*unit) hp,Nat.mul_le_mul_right (unit^2) hf]
  have h₃ : D*n^2+(y*n)^2 ≤ (p*n)^2 := by
    unfold D p
    nlinarith only [Nat.mul_le_mul_right (n^2) hr]
  have he := small_root (Nat.mul_pos (by unfold p; omega) hn) h₁ h₂ h₃
  have hw : S.card*unit ≤ (p-y)*n := by rw [Nat.sub_mul]; omega
  apply (Nat.mul_le_mul_right unit hs).trans
  rw [add_mul,add_mul,add_comm]
  exact Nat.add_le_add hb.high hw

def trial (D p : ℕ) :=
  let u := p^2-D
  let x := min (Spark.root u 8 p) p
  if x*x ≤ u then x else x-1

def checked (D p : ℕ) :=
  if D+(trial D p)^2 ≤ p^2 then p-trial D p else unit

def smallCharge (Δ lo hi z : ℕ) :=
  if hi < z then hi+checked (4*Δ*unit-lo*(2*unit-lo)) (2*(z-hi)) else unit

theorem thin_plus (h : Atlas n A a) (hn : 300 ≤ n) (hb : Pine.Band n A lo hi)
    (hz : z*n ≤ L*unit) (hu : deficit n A*unit ≤ 4*Δ*n^2) :
    (Holes.allowed n A L).card*unit ≤ smallCharge Δ lo hi z*n := by
  have ht : (Holes.allowed n A L).card*unit ≤ unit*n :=
    (Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans_eq (card_board n))).trans_eq
      (mul_comm ..)
  unfold smallCharge
  split
  · rename_i he
    unfold checked
    split
    · exact interior h he hb hz hu (by omega) (by assumption)
    exact ht.trans (Nat.mul_le_mul_right n (Nat.le_add_left _ _))
  exact ht

end ShortBound.CoastReach
end
end Conjectures.Erdos272
