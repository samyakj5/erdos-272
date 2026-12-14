module

public import Conjectures.Erdos272.CedarSteps

/-! Pairing the exact exterior charge with a no-reservation estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Maple
open scoped Classical
open CloseRows Holes PairRay.DescentArm Slope Reach
open Hit (Base firstG laterG norm_later witness_fan column_fan)
open Cedar (sufficient rootPrice across)
variable {n N d k H s t v E U L : ℕ} {S D Z : Block} {G F : Family}

def residual (k s E L g : ℕ) :=
  if 4*s+2 ≤ k then rootPrice (4*E+5*g+L) (2*E+(3*s+5)*g) s
  else rootPrice (5*E+5*s*g+L) (2*E+3*s*g) s

private theorem scaled {M B C B' C' U : ℕ} (hm : 4*M^2 ≤ 4*C*M+(s-1)*B^2)
    (hb : B*unit ≤ B'*n) (hc : C*unit ≤ U+C'*n) :
    4*(M*unit)^2 ≤ 4*(U+C'*n)*(M*unit)+(s-1)*(B'*n)^2 := by
  have hp := Nat.mul_le_mul_left (s-1) (Nat.pow_le_pow_left hb 2)
  have hq := Nat.mul_le_mul_right (4*M*unit) hc
  nlinarith only [hp,hq,Nat.mul_le_mul_right (unit^2) hm]


private theorem bound_quadratic {M B C U : ℕ}
    (hm : 4*M^2 ≤ 4*(U+C*n)*M + (s-1)*(B*n)^2) (hc : 0 < C) :
    M ≤ U+rootPrice C B s*n := by
  let r := rootPrice C B s
  obtain ⟨hr,hu⟩ := sufficient C B s hc
  change M ≤ U+r*n
  by_contra! ht
  have h1 : r*n < M := by omega
  have h2 := Nat.mul_lt_mul_of_pos_right ht (show 0 < M by omega)
  have h₃ : r-C+C = r := Nat.sub_add_cancel hr
  change (s-1)*(B*B) ≤ 4*r*(r-C) at hu
  nlinarith only [hm,h2,Nat.mul_le_mul_right (n^2) hu,Nat.mul_le_mul_right ((r-C)*n) h1.le,
    congrArg (fun i => i*n*M) h₃]

theorem first_residual (h : Batch n k s d Z G) (hs : 0 < s) (he : Z.card*unit ≤ E*n)
    (hdebit : Z.card*unit ≤ U + L*n) (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hN : 150 ≤ N) (hn : N ≤ n) (hH : 0 < H) (hD : Base G H) :
    G.card*unit ≤ U + residual k s E L (laterG N k s H d (max v 1))*n := by
  let a := length k s
  let g := laterG N k s H d (max v 1)
  have ha : 0 < a := by unfold a length; have := h.long; omega
  let w := min (min (n/a) (2*H)) (min d H*max v 1)
  have hf (z : ℤ) : (fans G z).card ≤ w := le_min
    (le_min (batch_g h z) (witness_fan h hD z)) (column_fan h hD (fun x z => (hv x z).trans (le_max_left ..)) z)
  have hg : w*unit ≤ g*n := norm_later ha hN hn H d (max v 1)
  have hg' : 0 < g := by
    have hj : unit ≤ up unit a*a := up_ge ha
    have hj' : 2*H*unit ≤ up (2*H*unit) N*N := up_ge (by omega)
    have hj'' : min d H*max v 1*unit ≤ up (min d H*max v 1*unit) N*N := up_ge (by omega)
    have hd := h.step_pos
    exact lt_min (lt_min (Nat.pos_of_mul_pos_right (unit_pos.trans_le hj))
      (Nat.pos_of_mul_pos_right ((show 0 < 2*H*unit by have := unit_pos; positivity).trans_le hj')))
      (Nat.pos_of_mul_pos_right ((show 0 < min d H*max v 1*unit by have := unit_pos; positivity).trans_le hj''))
  unfold residual
  split
  next hk =>
    have hb : (2*Z.card+(3*s+5)*w)*unit ≤ (2*E+(3*s+5)*g)*n := by
      nlinarith only [he,Nat.mul_le_mul_left (3*s+5) hg]
    have hc : (5*Z.card+5*w)*unit ≤ U + (4*E+5*g+L)*n := by
      nlinarith only [he,hdebit,Nat.mul_le_mul_left 5 hg]
    exact bound_quadratic (scaled (h.probe_quadratic hf hs hk) hb hc) (by positivity)
  have hb : (2*Z.card+3*s*w)*unit ≤ (2*E+3*s*g)*n := by
    nlinarith only [he,Nat.mul_le_mul_left (3*s) hg]
  have hc : (6*Z.card+5*s*w)*unit ≤ U + (5*E+5*s*g+L)*n := by
    nlinarith only [he,hdebit,Nat.mul_le_mul_left (5*s) hg]
  exact bound_quadratic (scaled (h.quadratic hf hs) hb hc) (by positivity)



theorem bound_second {b P : ℕ} (h : Batch n k s d Z F) (hD : Base F H) (hN : 150 ≤ N)
    (hn : N ≤ n)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v)
    (hs : ∀ x y, (touch (column F d x) (Z ∩ stripe n d y)).card ≤ b)
    (hm : ∀ x, (column F d x).card*unit ≤ U + E*n + (P+s*v)*unit) :
    F.card*unit ≤ U + across N s E (laterG N k s H d v) v b P*n := by
  have ha : 0 < length k s := by unfold length; have := h.long; omega
  let w := min (min (n/length k s) (2*H)) (min d H*v)
  have hf (z : ℤ) : (fans F z).card ≤ w := le_min
    (le_min (batch_g h z) (witness_fan h hD z)) (column_fan h hD hv z)
  have hg := norm_later ha hN hn H d v
  have hh {a : ℕ} : a ≤ up a N*n :=
    (up_ge (by omega)).trans (Nat.mul_le_mul_left _ hn)
  have hg' : s*w*unit ≤ s*laterG N k s H d v*n := (mul_assoc ..).le.trans ((Nat.mul_le_mul_left s hg).trans (mul_assoc ..).symm.le)
  have h₁ := hh (a:=(2*s+1)*(b+s*v)*unit)
  have h₂ := hh (a:=(2*s-1)*b*unit)
  have h₃ := hh (a:=(P+s*v)*unit)
  unfold Cedar.across
  rw [add_mul _ _ n,max_mul_of_nonneg _ _ (Nat.zero_le _),add_mul _ _ n,add_mul _ _ n]
  by_cases hc : ∀ x, (column F d x).card ≤ b+s*v
  · have he := Nat.mul_le_mul_right unit (h.small_columns hf hc)
    rw [add_mul] at he
    exact he.trans ((Nat.add_le_add (h₁.trans (le_max_left ..)) hg').trans (Nat.le_add_left ..))
  push Not at hc
  obtain ⟨x,hx⟩ := hc
  have hr := Nat.mul_le_mul_right unit (h.fan_remainder hf hv hs hx)
  have ht := hm x
  have hw := congrArg (fun a => a*unit) (card_sdiff_add_card_eq_card (column_sub F d x))
  rw [add_mul] at hw hr
  rw [← hw,add_comm]
  apply le_trans (Nat.add_le_add ht hr)
  rw [add_assoc (U),add_assoc (U),← add_assoc _ _ (s*w*unit)]
  exact Nat.add_le_add_left (Nat.add_le_add ((Nat.add_le_add (Nat.add_le_add_left h₃ _) h₂).trans
    (le_max_right ..)) hg') _


end ShortBound.Maple
end
end Conjectures.Erdos272
