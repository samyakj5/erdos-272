module

public import Conjectures.Erdos272.LabelRate

/-! Scaling the quadratic and residue-class bounds without a floating point square root. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound

open CloseRows
variable {E R g v w₀ : ℕ} {Z : Block}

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

theorem batch_g (h : Batch n k s d Z G) (z : ℤ) :
    (fans G z).card ≤ n / length k s :=
  (Nat.le_div_iff_mul_le (show 0 < length k s by unfold length; have := h.long; omega)).mpr
    (h.all_fan z)

theorem normalize_g (ha : 0 < m) (n : ℕ) :
    n/m*unit ≤ up unit m*n := by
  apply mul_cancel ha
  nlinarith only [Nat.mul_le_mul_right unit (Nat.div_mul_le_self n m),
    Nat.mul_le_mul_right n (up_ge (a:=unit) ha)]

theorem bound_first (h : Batch n k s d Z G) (hs : 0 < s) (he : Z.card*unit ≤ E*n) :
    G.card*unit ≤ firstRate s E (up unit (length k s))*n := by
  let a := length k s
  let g := up unit a
  have ha : 0 < a := by unfold a length; have := h.long; omega
  have hg : n/a*unit ≤ g*n := normalize_g ha n
  have hg' : 0 < g := by
    have hj : unit ≤ g*a := up_ge ha
    exact Nat.pos_of_mul_pos_right (unit_pos.trans_le hj)
  have hb : (2*Z.card+3*s*(n/a))*unit ≤ (2*E+3*s*g)*n := by
    nlinarith only [he,Nat.mul_le_mul_left (3*s) hg]
  have hc : (6*Z.card+5*s*(n/a))*unit ≤ (6*E+5*s*g)*n := by
    nlinarith only [he,Nat.mul_le_mul_left (5*s) hg]
  exact bound_quadratic (scaled (h.quadratic (batch_g h) hs) hb hc) (by positivity)

theorem bound_second (h : Batch n k s d Z G) (hn : 5000 ≤ n) (he : Z.card*unit ≤ E*n)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ w₀) :
    G.card*unit ≤ acrossRate s E (up unit (length k s)) v w₀*n := by
  have ha : 0 < length k s := by unfold length; have := h.long; omega
  have hg := normalize_g ha n
  have ht := h.linear (batch_g h) hv hw
  have hh {a : ℕ} : a ≤ up a 5000*n :=
    (up_ge (by decide)).trans (Nat.mul_le_mul_left _ hn)
  unfold acrossRate
  nlinarith only [Nat.mul_le_mul_right unit ht,he,Nat.mul_le_mul_left s hg,
    hh (a:=(2*s+2)*((w₀+s)*v)*unit)]

end ShortBound

end
end Conjectures.Erdos272
