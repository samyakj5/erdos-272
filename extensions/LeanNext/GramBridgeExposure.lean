module

public import LeanNext.SevenBridgeRates
public import Conjectures.Erdos272.AtollSecure
public import Conjectures.Erdos272.AtollFan

/-!
Integer form of the unseen-partner estimates for the two-label
layer. All numerical parameters are in board units. The variable
D bounds the ordinary deficit, while i and o enclose the exterior.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramBridge
open Finset CloseRows ShortBound Holes
open scoped BigOperators Classical
noncomputable section

variable {n d k D i o t z x b j : ℕ} {A G H : Family} {a y r : ℤ} {Z : Block}

def rectangleCap (z t : ℕ) :=
  if t^2 ≤ z then (z+t^2)/t else 2*t-Nat.sqrt (4*(t^2-z))

private theorem rectangleBound (ht : 0 < t)
    (first : x*t ≤ z+t^2) (second : 4*x*t ≤ 4*z+x^2) :
    x ≤ rectangleCap z t := by
  unfold rectangleCap
  split
  · exact (Nat.le_div_iff_mul_le ht).mpr first
  next high =>
    have less : x ≤ 2*t := by
      by_contra! bad
      have h := Nat.mul_lt_mul_of_pos_right bad ht
      nlinarith only [first,h,high]
    have bound : 4*(t^2-z) ≤ (2*t-x)^2 := by
      have sub := le_of_not_ge high
      zify [less,sub] at second ⊢
      nlinarith only [second]
    have root : Nat.sqrt (4*(t^2-z)) ≤ 2*t-x := by
      have sq := (Nat.sqrt_le _).trans bound
      by_contra! high
      have grow := Nat.mul_self_lt_mul_self high
      rw [pow_two (2*t-x)] at sq
      exact grow.not_ge sq
    omega

private theorem exteriorCost (h : Atlas n A a) (hd : deficit n A ≤ D)
    (hl : i ≤ (exterior n A).card) :
    (Holes.holes A).card ≤ (D-i*(2*n-i))/4 := by
  let e := (exterior n A).card
  have cap : e ≤ n := by unfold e; have := h.cut; omega
  have inc : i*(2*n-i) ≤ e*(2*n-e) := by
    change i ≤ e at hl
    have s : i ≤ 2*n := by omega
    have r : e ≤ 2*n := by omega
    zify [s,r] at hl cap ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl)
      (show (0:ℤ) ≤ 2*n-i-e by omega)]
  have space : 4*(Holes.holes A).card+e*(2*n-e) ≤ D := h.space.trans hd
  omega

def exposed (n D i o t : ℕ) :=
  if t ≤ o then n else min n (o+rectangleCap ((D-i*(2*n-i))/4) (t-o))

theorem exposedBound (h : Atlas n A a) (hd : deficit n A ≤ D)
    (hl : i ≤ (exterior n A).card) (hu : (exterior n A).card ≤ o) (t : ℕ) :
    (Holes.allowed n A t).card ≤ exposed n D i o t := by
  have trivial : (Holes.allowed n A t).card ≤ n := (card_filter_le ..).trans_eq (card_board n)
  unfold exposed
  split
  · exact trivial
  next big =>
    refine le_min trivial ?_
    let V := Holes.allowed n A t ∩ region A
    have need (x : ℤ) (hx : x ∈ V) : t-o ≤ (degreeSet A x).card := by
      have m := (mem_allowed.mp (mem_inter.mp hx).1).2.trans (Holes.miss n A x)
      omega
    obtain ⟨first,second⟩ := h.rectangles inter_subset_right need
    have cost := exteriorCost h hd hl
    have price : V.card ≤ rectangleCap ((D-i*(2*n-i))/4) (t-o) :=
      rectangleBound (by omega) (first.trans (Nat.add_le_add_right cost _))
        (second.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cost) _))
    refine le_trans ?_ (Nat.add_le_add hu price)
    apply count_union
    intro x hx
    by_cases vis : x ∈ region A
    · exact .inr (mem_inter.mpr ⟨hx,vis⟩)
    exact .inl (mem_sdiff.mpr ⟨(mem_allowed.mp hx).1,vis⟩)

def stretchOK (n k d D o : ℕ) :=
  let w := max (3*d) (n/4)
  decide (2*w ≤ n ∧ D+(n+1-4*w)^2 < (n+1-2*w)^2 ∧ o < (k-6)*d)

private theorem safe (h : Atlas n A a) (size : 9 ≤ k) (hd : deficit n A ≤ D)
    (ho : (exterior n A).card ≤ o) (test : stretchOK n k d D o = true) :
    Atoll.Safe n k 2 d A a := by
  let w := max (3*d) (n/4)
  have pass : 2*w ≤ n ∧ D+(n+1-4*w)^2 < (n+1-2*w)^2 ∧ o < (k-6)*d :=
    of_decide_eq_true test
  have gap := Pine.gap h pass.1 (lt_of_le_of_lt (Nat.add_le_add_right hd _) pass.2.1)
  refine ⟨Atoll.Wide.of_gap h gap ?_,by omega,?_⟩
  · exact le_max_left _ _
  rw [show k-2*2-2 = k-6 by omega]
  exact ho.trans_lt pass.2.2

def need (n k d D o j : ℕ) :=
  if stretchOK n k d D o then
    min n ((if j = 0 then k-4 else (j+1)*(k-3)-2)*d)
  else Spur.extent k 2 j*d

theorem membership (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (size : 9 ≤ k) (hd : deficit n A ≤ D) (ho : (exterior n A).card ≤ o)
    (many : j < (fans (column H d r) y).card) :
    y ∈ Holes.allowed n A (need n k d D o j) := by
  have basic := Spur.repeated (by decide : 0 < 2) l h sub many
  unfold need
  split
  case isFalse => exact basic
  next pass =>
    have use := safe l.atlas size hd ho pass
    obtain ⟨yb,_⟩ := mem_allowed.mp basic
    refine mem_allowed.mpr ⟨yb,?_⟩
    by_cases hregion : y ∈ region A
    · apply (min_le_right ..).trans
      split
      next zero =>
        subst j
        obtain ⟨S,hs⟩ := card_pos.mp many
        have mem := (mem_filter.mp hs).2
        have inH := column_sub _ _ _ (mem_filter.mp hs).1
        have active := Atoll.mask l h sub inH mem
        have eligibility := Spur.repeated (by decide : 0 < 2) l h sub many
        rw [Spur.extent,zero_mul,add_zero] at eligibility
        have hz : y ∈ Atoll.zone n k 2 d A a := mem_filter.mpr ⟨eligibility,active⟩
        have room := (mem_allowed.mp (Atoll.safe_sub use hz)).2
        rwa [show k-2-2 = k-4 by omega] at room
      have room := Atoll.improved l h sub use hregion many
      rwa [show k-2-1 = k-3 by omega] at room
    exact (min_le_left ..).trans (Atoll.all_hidden (mem_sdiff.mpr ⟨yb,hregion⟩))

end
end Conjectures.Erdos272.Middle.GramBridge
