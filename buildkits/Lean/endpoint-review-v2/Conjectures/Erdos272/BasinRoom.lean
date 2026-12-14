module

public import Conjectures.Erdos272.RiseRegion

/-! Scale the available endpoint expansion using the known exterior fraction. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n k d s t g N M H Δ lo hi u : ℕ} {x a : ℤ} {A F G : Family} {S T Z V : Block}

open Pine (Gap Band)
def Room (Δ lo hi u : ℕ) : Prop :=
  lo ≤ hi ∧ hi+2500 ≤ u ∧ u ≤ unit ∧
    4*Δ*unit < (u-2500)^2 + 2*(unit-(u-2500))*lo

private theorem ratio {r e x D : ℕ}
    (hl : lo*n ≤ e*unit) (hq : (u-2500)*n ≤ x*unit) (he : lo ≤ u-2500)
    (hu : u ≤ unit) (hs : x+2*r=n+1)
    (hd : D*unit ≤ 4*Δ*n^2) (hn : 0 < n)
    (hc : 4*Δ*unit < (u-2500)^2 + 2*(unit-(u-2500))*lo) :
    D < x^2+4*r*e := by
  apply Nat.lt_of_mul_lt_mul_right (a:=unit^2)
  let t := u-2500
  have hm : lo*n ≤ t*n := Nat.mul_le_mul_right n he
  have hw : x*unit+t*n ≥ 2*(lo*n) := by unfold t at *; omega
  have hv : t+(unit-t) = unit := Nat.add_sub_of_le (by unfold t; omega)
  have hp : (t^2 + 2*(unit-t)*lo)*n^2 ≤ (x^2+4*r*e)*unit^2 := by
    change t*n ≤ _ at hq
    zify at hs hv hq hw hl ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hw),
      congrArg (fun a => 2*a*(lo:ℤ)*n*unit) hs,
      congrArg (fun a => 2*a*(lo:ℤ)*n*n) hv,
      mul_nonneg (show (0:ℤ) ≤ 4*r*unit by positivity) (sub_nonneg.mpr hl),
      show (0:ℤ) ≤ 2*lo*n*unit by positivity]
  apply lt_of_lt_of_le _ hp
  unfold t
  nlinarith only [Nat.mul_le_mul_left unit hd,
    Nat.mul_lt_mul_of_pos_right hc (show 0 < n^2 by positivity)]

theorem push (h : Atlas n A a) (hn : 400 ≤ n) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hb : Pine.Band n A lo hi) (hc : Room Δ lo hi u) :
    ∃ r, 2*r ≤ n ∧ n*unit ≤ u*n + 2*r*unit ∧ Gap A r := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hc
  let q := u*n/unit
  let r := (n-q+1)/2
  let e := (exterior n A).card
  let x := n+1-2*r
  have hh : q*unit ≤ u*n := Nat.div_mul_le_self ..
  have hh' : u*n < (q+1)*unit :=
    (Nat.div_lt_iff_lt_mul unit_pos).mp (Nat.lt_succ_self q)
  have hq : e+1 ≤ q ∧ q ≤ n := by
    have hv : u*n ≤ unit*n := Nat.mul_le_mul_right n h₂
    have hw : (hi+2500)*n ≤ u*n := Nat.mul_le_mul_right n h₁
    have ht : e*unit ≤ hi*n := hb.high
    rw [add_mul] at hw
    unfold unit at *
    omega
  have cut : e+(region A).card=n := by unfold e; have := h.cut; omega
  have hr : 2*r ≤ (region A).card := by unfold r; omega
  have hr₀ : n ≤ 2*r+q := by unfold r; omega
  have hr₁ : q ≤ x := by unfold x r; omega
  have hq' : n*unit ≤ u*n+2*r*unit := by
    have hv := Nat.mul_le_mul_right unit hr₀
    rw [add_mul] at hv
    omega
  have hxr : x+2*r=n+1 := by unfold x; omega
  have hxl : (u-2500)*n ≤ x*unit := by
    rw [Nat.sub_mul]
    unfold unit at *
    omega
  have hd := ratio hb.low hxl (by omega) h₂ hxr hu (by omega) h₃
  change deficit n A < x^2+4*r*e at hd
  have hh : r*((region A).card+1) < A.card+r*r := by
    nlinarith only [h.eq,hd,congrArg (fun a => a^2) hxr,
      congrArg (fun a => 4*r*a) cut,congrArg (fun a => 4*r*a) hxr]
  obtain ⟨s,hs,hs',hg⟩ := Rise.active h hr hh
  exact ⟨s,hs',hq'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)) _),hg⟩

end ShortBound.Basin
end
end Conjectures.Erdos272
