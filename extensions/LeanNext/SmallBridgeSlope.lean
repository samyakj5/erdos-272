module

public import LeanNext.SmallBridgePrefix

/-! At q = ceil(n/7), the first q steps together cost one
half of the ordinary deficit, apart from one label. The tails
at rates one and four cost at most the other half. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeTail
open Finset Holes CloseRows ShortBound
open scoped Classical BigOperators
noncomputable section

variable {n m q t u J K D z X Y o : ℕ} {A G : Family} {a c : ℤ}

def ready (n q : ℕ) :=
  let V := (n+1-4*q)^2
  let U := n+1-2*q
  let J := n/4
  let K := n/5
  decide (0 < q ∧ q < K ∧ n ≤ 7*q ∧ 5*q ≤ n+1 ∧
    V ≤ q*(2*n-q) ∧ V+2*J*J ≤ 2*J*n ∧ V+2*(4*K)*(4*K) ≤ 2*(4*K)*n ∧
    V+8*q*U ≤ 2*U*U)

private theorem early_bill (cap : D+8*q*u ≤ 2*u*u) (pos : 0 < u)
    (geom : z-1 ≤ u ∧ (z-1)*(2*u) ≤ D+(z-1)*(z-1)) :
    8*q*z ≤ D+8*q := by
  let t := z-1
  have top : t ≤ u := geom.1
  have area : t*(2*u) ≤ D+t*t := geom.2
  have pre : t*u ≤ D := by
    nlinarith only [area,Nat.mul_le_mul_left t top]
  have high : t+8*q ≤ 2*u := by
    apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [pre,cap]
  have small : z ≤ t+1 := by unfold t; omega
  nlinarith only [Nat.mul_le_mul_left t high,area,Nat.mul_le_mul_left (8*q) small]

private theorem late_bill (small : q < K) (first : K ≤ J)
    (bound : 4*J ≤ 7*q) (limit : 5*K ≤ 7*q)
    (left : 2*(1*J)*X ≤ (J-q)*D) (right : 2*(4*K)*Y ≤ (K-q)*D) :
    4*(X+Y) ≤ D := by
  have h1 : 14*X ≤ 3*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < J by omega)
    linarith only [left,Nat.mul_le_mul_right D (show 7*(J-q) ≤ 3*J by omega)]
  have h2 : 28*Y ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < K by omega)
    linarith only [right,Nat.mul_le_mul_right D (show 7*(K-q) ≤ 2*K by omega)]
  omega

set_option maxHeartbeats 1800000 in
theorem slope (data : Data n 6 A G a) (all : ∀ S ∈ G, c ∈ core S)
    (ok : ready n q = true) (many : 2*q*(n+1-2*q) < A.card) :
    2*(near G 1).card ≤ 4*q+deficit n A := by
  let V := (n+1-4*q)^2
  let U := n+1-2*q
  have check : 0 < q ∧ q < n/5 ∧ n ≤ 7*q ∧ 5*q ≤ n+1 ∧
      V ≤ q*(2*n-q) ∧ V+2*(n/4)*(n/4) ≤ 2*(n/4)*n ∧
      V+2*(4*(n/5))*(4*(n/5)) ≤ 2*(4*(n/5))*n ∧ V+8*q*U ≤ 2*U*U :=
    of_decide_eq_true ok
  obtain ⟨pos,small,bound,room,cut,first,second,cap⟩ := check
  have large : deficit n A < V := by
    have h1 : n+1-4*q+4*q = n+1 := by omega
    have h2 : n+1-4*q+2*q = n+1-2*q := by omega
    unfold V
    nlinarith only [data.atlas.eq,many,congrArg (fun z => z^2) h1,
      congrArg (fun z => q*z) h2]
  let o := (exterior n A).card
  have out : o < q := by
    have max : o ≤ n := by unfold o; have := data.atlas.cut; omega
    have area : o*(2*n-o) ≤ deficit n A := by unfold o; have := data.atlas.space; omega
    by_contra! bad
    have aux : 0 ≤ ((o:ℤ)-q)*(2*(n:ℤ)-o-q) := mul_nonneg (by omega) (by omega)
    have top := large.trans_le cut
    rw [Nat.mul_sub] at top area
    have ho := Nat.mul_le_mul_left o (show o ≤ 2*n by omega)
    have hq := Nat.mul_le_mul_left q (show q ≤ 2*n by omega)
    have h1 : o*(2*n) ≤ deficit n A+o*o := by omega
    have h2 : deficit n A+q*q < q*(2*n) := by omega
    zify at h1 h2
    nlinarith only [h1,h2,aux]
  unfold o at out
  have geom := LargeHeightSeparator.geometry data.good data.inside subset_union_right
    data.atlas (marked (q:=q) data) pos room many
  have low := early_bill (D := deficit n A) (q:=q) (u:=U)
    (by omega) (by unfold U; omega) geom
  have l := price (L:=1) (q:=q) (J:=n/4) data.atlas (by decide)
    (by omega) (by omega) (by simp only [one_mul]; omega)
  have r := price (L:=4) (q:=q) (J:=n/5) data.atlas (by decide)
    (by omega) (by omega) (by omega)
  have high := late_bill (J:=n/4) small (by omega) (by omega) (by omega) l r
  have use := prefix_count (q:=q) data all (by omega)
  linarith only [low,high,use]

end
end Conjectures.Erdos272.Middle.SmallBridgeTail
