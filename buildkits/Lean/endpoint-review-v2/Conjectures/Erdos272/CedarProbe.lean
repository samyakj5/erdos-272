module

public import Conjectures.Erdos272.DescentHitProbe

/-! Quadratic bound with a short integer square root certificate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Cedar
open scoped Classical
open CloseRows Holes PairRay.DescentArm Slope Reach
open Hit (Base firstG laterG norm witness_fan)
variable {n N d k H s t v E : ℕ} {S D Z : Block} {G : Family}

def rootPrice (C B s : ℕ) :=
  let h := (s-1)*(B*B)
  let x := Reach.iterateRoot (C*C+h) 4 (2*C+s*B)
  let y := 1+(C+x)/2
  if C ≤ y ∧ h ≤ 4*y*(y-C) then y else C+up h (4*C)

def residual (s E g : ℕ) := rootPrice (4*E+5*g) (2*E+(3*s+5)*g) s

theorem sufficient (C B s : ℕ) (hc : 0 < C) :
    C ≤ rootPrice C B s ∧ (s-1)*(B*B) ≤ 4*(rootPrice C B s)*(rootPrice C B s-C) := by
  unfold rootPrice
  dsimp only
  split
  · assumption
  constructor
  · omega
  rw [Nat.add_sub_cancel_left]
  exact (up_ge (by omega : 0 < 4*C)).trans (by rw [mul_comm]; gcongr; omega)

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
    (hk : 4*s+2 ≤ k) (hN : 150 ≤ N) (hn : N ≤ n) (hH : 0 < H) (hD : Base G H) :
    G.card*unit ≤ Z.card*unit + residual s E (firstG N k s H)*n := by
  let a := length k s
  let g := firstG N k s H
  have ha : 0 < a := by unfold a length; have := h.long; omega
  let w := min (n/a) (2*H)
  have hf (z : ℤ) : (fans G z).card ≤ w := le_min (batch_g h z) (witness_fan h hD z)
  have hg : w*unit ≤ g*n := Hit.norm ha hN hn H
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


end ShortBound.Cedar

end
end Conjectures.Erdos272
