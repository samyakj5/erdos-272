module

public import Conjectures.Erdos272.CoreProbe

/-! Scaled bound for long cores. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Probe

open CloseRows
variable {E : ℕ} {Z : Block}
private theorem scaled {M B C B' C' : ℕ} (hm : 4*M^2 ≤ 4*C*M+(s-1)*B^2)
    (hb : B*unit ≤ B'*n) (hc : C*unit ≤ C'*n) :
    4*(M*unit)^2 ≤ 4*C'*n*(M*unit)+(s-1)*(B'*n)^2 := by
  have hp := Nat.mul_le_mul_left (s-1) (Nat.pow_le_pow_left hb 2)
  have hq := Nat.mul_le_mul_right (4*M*unit) hc
  nlinarith only [hp,hq,Nat.mul_le_mul_right (unit^2) hm]

private theorem bound_quadratic {M B C : ℕ}
    (hm : 4*M^2 ≤ 4*C*n*M + (s-1)*(B*n)^2) (hc : 0 < C) :
    M ≤ (C + up ((s-1)*(B*B)) (4*C))*n := by
  let u := up ((s-1)*(B*B)) (4*C)
  have hh : (s-1)*(B*B) ≤ u*(4*C) := up_ge (by omega)
  change M ≤ (C+u)*n
  by_contra! ht
  have h1 : C*n < M := by nlinarith only [ht,Nat.zero_le (u*n)]
  have h2 := Nat.mul_lt_mul_of_pos_right ht (show 0 < M by omega)
  nlinarith only [hm,h2,Nat.mul_le_mul_right (n^2) hh,Nat.mul_le_mul_right (u*n) h1.le]

def rateLong (s E g : ℕ) : ℕ :=
  let C := 5*E+5*g
  let B := 2*E+(3*s+5)*g
  C + up ((s-1)*(B*B)) (4*C)

def first (k s E g : ℕ) : ℕ :=
  if 4*s+2 ≤ k then rateLong s E g else firstRate s E g

theorem first_bound (h : Batch n k s d Z G) (hs : 0 < s) (he : Z.card*unit ≤ E*n) :
    G.card*unit ≤ first k s E (up unit (length k s))*n := by
  unfold first
  split
  case isFalse => exact bound_first h hs he
  rename_i hk
  let a := length k s
  let g := up unit a
  have ha : 0 < a := by unfold a length; have := h.long; omega
  have hg : n/a*unit ≤ g*n := normalize_g ha n
  have hg' : 0 < g := by
    have hj : unit ≤ g*a := up_ge ha
    exact Nat.pos_of_mul_pos_right (unit_pos.trans_le hj)
  have hb : (2*Z.card+(3*s+5)*(n/a))*unit ≤ (2*E+(3*s+5)*g)*n := by
    nlinarith only [he,Nat.mul_le_mul_left (3*s+5) hg]
  have hc : (5*Z.card+5*(n/a))*unit ≤ (5*E+5*g)*n := by
    nlinarith only [he,Nat.mul_le_mul_left 5 hg]
  exact bound_quadratic (scaled (h.probe_quadratic (batch_g h) hs hk) hb hc) (by positivity)

end ShortBound.Probe
end
end Conjectures.Erdos272

