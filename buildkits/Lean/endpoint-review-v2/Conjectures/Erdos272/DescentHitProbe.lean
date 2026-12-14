module

public import Conjectures.Erdos272.DescentHitFan

/-! Per-step charges with a small common set meeting all cores. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Hit
open scoped Classical
open CloseRows Holes PairRay.DescentArm Slope Reach
variable {n N d k H s t v E : ℕ} {S D Z : Block} {G : Family}

def firstG (N k s H : ℕ) := min (up unit (length k s)) (up (2*H*unit) N)

def laterG (N k s H d v : ℕ) := min (firstG N k s H) (up (min d H*v*unit) N)

theorem norm (ha : 0 < length k s) (hN : 150 ≤ N) (hn : N ≤ n) (H : ℕ) :
    min (n/length k s) (2*H)*unit ≤ firstG N k s H*n := by
  unfold firstG
  rw [min_mul_of_nonneg _ _ (Nat.zero_le _),min_mul_of_nonneg _ _ (Nat.zero_le _)]
  exact min_le_min (normalize_g ha n) ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn))

theorem norm_later (ha : 0 < length k s) (hN : 150 ≤ N) (hn : N ≤ n) (H d v : ℕ) :
    min (min (n/length k s) (2*H)) (min d H*v)*unit ≤ laterG N k s H d v*n := by
  unfold laterG
  rw [min_mul_of_nonneg _ _ (Nat.zero_le unit),min_mul_of_nonneg _ _ (Nat.zero_le n)]
  exact min_le_min (norm ha hN hn H) ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn))

private theorem scaled {M B C B' C' U : ℕ} (hm : 4*M^2 ≤ 4*C*M+(s-1)*B^2)
    (hb : B*unit ≤ B'*n) (hc : C*unit ≤ U+C'*n) :
    4*(M*unit)^2 ≤ 4*(U+C'*n)*(M*unit)+(s-1)*(B'*n)^2 := by
  have hp := Nat.mul_le_mul_left (s-1) (Nat.pow_le_pow_left hb 2)
  have hq := Nat.mul_le_mul_right (4*M*unit) hc
  nlinarith only [hp,hq,Nat.mul_le_mul_right (unit^2) hm]

private theorem bound_quadratic {M B C U : ℕ}
    (hm : 4*M^2 ≤ 4*(U+C*n)*M + (s-1)*(B*n)^2) (hc : 0 < C) :
    M ≤ U+(C + up ((s-1)*(B*B)) (4*C))*n := by
  let u := up ((s-1)*(B*B)) (4*C)
  have hh : (s-1)*(B*B) ≤ u*(4*C) := up_ge (by omega)
  change M ≤ U+(C+u)*n
  by_contra! ht
  have h1 : C*n < M := by nlinarith only [ht,Nat.zero_le (u*n),Nat.zero_le U]
  have h2 := Nat.mul_lt_mul_of_pos_right ht (show 0 < M by omega)
  nlinarith only [hm,h2,Nat.mul_le_mul_right (n^2) hh,Nat.mul_le_mul_right (u*n) h1.le]

theorem first_residual (h : Batch n k s d Z G) (hs : 0 < s) (he : Z.card*unit ≤ E*n)
    (hk : 4*s+2 ≤ k) (hN : 150 ≤ N) (hn : N ≤ n) (hH : 0 < H) (hD : Base G H) :
    G.card*unit ≤ Z.card*unit + residual s E (firstG N k s H)*n := by
  let a := length k s
  let g := firstG N k s H
  have ha : 0 < a := by unfold a length; have := h.long; omega
  let w := min (n/a) (2*H)
  have hf (z : ℤ) : (fans G z).card ≤ w := le_min (batch_g h z) (witness_fan h hD z)
  have hg : w*unit ≤ g*n := norm ha hN hn H
  have hg' : 0 < g := by
    have hj : unit ≤ up unit a*a := up_ge ha
    have hj' : 2*H*unit ≤ up (2*H*unit) N*N := up_ge (by omega)
    exact lt_min (Nat.pos_of_mul_pos_right (unit_pos.trans_le hj))
      (Nat.pos_of_mul_pos_right ((show 0 < 2*H*unit by have := unit_pos; positivity).trans_le hj'))
  have hb : (2*Z.card+(3*s+5)*w)*unit ≤ (2*E+(3*s+5)*g)*n := by
    nlinarith only [he,Nat.mul_le_mul_left (3*s+5) hg]
  have hc : (5*Z.card+5*w)*unit ≤ Z.card*unit + (4*E+5*g)*n := by
    nlinarith only [he,Nat.mul_le_mul_left 5 hg]
  exact bound_quadratic (scaled (h.probe_quadratic hf hs hk) hb hc) (by positivity)

end ShortBound.Hit

end
end Conjectures.Erdos272
