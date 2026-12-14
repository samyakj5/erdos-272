module

public import Conjectures.Erdos272.PineStripe

/-! Pay for initial stripe labels using the first label allowance. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Pine
open scoped Classical
open Holes CloseRows Reach
open Hit (Base laterG witness_fan column_fan norm_later)
variable {n N d k s t v E H : ℕ} {F : Family} {Z : Block}

def small (d s b v q : ℕ) :=
  let K := 2*s+1
  let j := min d K
  (K-j)*b+j*(2+q)+K*(s*v)

private theorem shift (d K b x q Z : ℕ) :
    K*(min b (Z/d+2+q)+x) ≤ Z+((K-min d K)*b + min d K*(2+q)+K*x) := by
  let j := min d K
  let m := min b (Z/d+2+q)
  have h₁ : (K-j)*m ≤ (K-j)*b := Nat.mul_le_mul_left _ (min_le_left ..)
  have h₂ : j*m ≤ j*(Z/d+2+q) := Nat.mul_le_mul_left _ (min_le_right ..)
  have h₃ : j*(Z/d) ≤ Z := (Nat.mul_le_mul_right _ (min_le_left ..)).trans
    ((mul_comm ..).le.trans (Nat.div_mul_le_self ..))
  have h₄ : K-j+j=K := Nat.sub_add_cancel (min_le_right ..)
  change K*(m+x) ≤ Z+((K-j)*b+j*(2+q)+K*x)
  nlinarith only [h₁,h₂,h₃,congrArg (fun a => a*m) h₄]

def across (N d s E g v b q F : ℕ) : ℕ :=
  max (up (small d s b v q*unit) N)
    (E+up ((F+s*v)*unit) N+up ((2*s-1)*b*unit) N) + s*g

theorem bound_second {b P q : ℕ} (h : Batch n k s d Z F) (hD : Base F H) (hN : 150 ≤ N)
    (hn : N ≤ n)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v)
    (hs : ∀ x y, (touch (column F d x) (Z ∩ stripe n d y)).card ≤ b)
    (h₀ : ∀ x y, (touch (column F d x) (Z ∩ stripe n d y)).card ≤ Z.card/d+2+q)
    (hm : ∀ x, (column F d x).card*unit ≤ Z.card*unit + E*n + (P+s*v)*unit) :
    F.card*unit ≤ Z.card*unit + across N d s E (laterG N k s H d v) v b q P*n := by
  have ha : 0 < length k s := by unfold length; have := h.long; omega
  let w := min (min (n/length k s) (2*H)) (min d H*v)
  have hf (z : ℤ) : (fans F z).card ≤ w := le_min
    (le_min (batch_g h z) (witness_fan h hD z)) (column_fan h hD hv z)
  have hg := norm_later ha hN hn H d v
  have hh {a : ℕ} : a ≤ up a N*n :=
    (up_ge (by omega)).trans (Nat.mul_le_mul_left _ hn)
  have hg' : s*w*unit ≤ s*laterG N k s H d v*n := (mul_assoc ..).le.trans ((Nat.mul_le_mul_left s hg).trans (mul_assoc ..).symm.le)
  have h₁ := hh (a:=small d s b v q*unit)
  let k₀ := min b (Z.card/d+2+q)
  have h₄ : (2*s+1)*(k₀+s*v)*unit ≤ Z.card*unit+up (small d s b v q*unit) N*n := by
    have ht := Nat.mul_le_mul_right unit (shift d (2*s+1) b (s*v) q Z.card)
    rw [add_mul Z.card] at ht
    exact ht.trans (Nat.add_le_add_left h₁ _)
  have hs₀ (x y : ℤ) : (touch (column F d x) (Z ∩ stripe n d y)).card ≤ k₀ :=
    le_min (hs x y) (h₀ x y)
  have h₂ := hh (a:=(2*s-1)*b*unit)
  have h₃ := hh (a:=(P+s*v)*unit)
  unfold Pine.across
  rw [add_mul _ _ n,max_mul_of_nonneg _ _ (Nat.zero_le _),add_mul _ _ n,add_mul _ _ n]
  by_cases hc : ∀ x, (column F d x).card ≤ k₀+s*v
  · have he := Nat.mul_le_mul_right unit (h.small_columns hf hc)
    rw [add_mul] at he
    rw [← add_assoc]
    exact he.trans (Nat.add_le_add (h₄.trans (Nat.add_le_add_left (le_max_left ..) _)) hg')
  push Not at hc
  obtain ⟨x,hx⟩ := hc
  have hr := Nat.mul_le_mul_right unit (h.fan_remainder hf hv hs₀ hx)
  have hb : (2*s-1)*k₀*unit ≤ up ((2*s-1)*b*unit) N*n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_left ..))).trans h₂
  have ht := hm x
  have hw := congrArg (fun a => a*unit) (card_sdiff_add_card_eq_card (column_sub F d x))
  rw [add_mul] at hw hr
  rw [← hw,add_comm]
  apply le_trans (Nat.add_le_add ht hr)
  rw [add_assoc (Z.card*unit),add_assoc (Z.card*unit),← add_assoc _ _ (s*w*unit)]
  exact Nat.add_le_add_left (Nat.add_le_add ((Nat.add_le_add (Nat.add_le_add_left h₃ _) hb).trans
    (le_max_right ..)) hg') _


end ShortBound.Pine
end
end Conjectures.Erdos272
