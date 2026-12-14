module

public import Conjectures.Erdos272.RiseRoom

/-! Bounds on accumulated losses from three tangents to the same quadratic. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Rise
open Holes CloseRows
open scoped Classical
variable {n k d s t g N M H Δ lo hi u : ℕ} {x a : ℤ} {A F G : Family} {S T Z V : Block}

open Pine (units)
variable {b C P v Q r : ℕ}
private theorem smooth (h : b^2 + Q*P ≤ C*b) (hq : 2*C ≤ v*Q) (hp : 0 < C)
    (r : ℕ) (hr : 16*r ≥ 64) :
    (16*r-64)*v*b + 128*P ≤ r^2*v*C := by
  apply Nat.le_of_mul_le_mul_left _ hp
  have hh : 64*b^2 + (16*r)*C*b ≤ 128*b^2 + r^2*C^2 := by
    zify
    nlinarith only [sq_nonneg (8*(b:ℤ)-r*C)]
  have hm := congrArg (fun t => t*v*C*b) (Nat.sub_add_cancel hr)
  nlinarith only [hm,Nat.mul_le_mul_right v hh,Nat.mul_le_mul_left (64*v) h,Nat.mul_le_mul_right (64*P) hq]

theorem tangent (h : Batch n k s d Z (atStep G s d))
    (hv : ∀ S ∈ atStep G s d, ∃ z ∈ V, z ∈ fringe S)
    (hg : ∀ z, (fans (atStep G s d) z).card ≤ g) (r : ℕ) (hr : 6 ≤ r) :
    (16*r-64)*units k s*(atStep G s d).card + 128*running (fun j => (atStep G j d).card) s ≤
      r^2*units k s*(units k s*V.card+(3*s+2)*g) := by
  let w := running (fun j => (atStep G j d).card) s
  let b := (atStep G s d).card
  let q := 2*V.card+3*g
  let C := units k s*V.card+(3*s+2)*g
  have h₁ : b^2 + q*w ≤ C*b := by
    have hd := joint h hv hg
    have hs := layer_sum G s d
    rw [running] at hs
    unfold b q w C units
    nlinarith only [hd,congrArg (fun t => (2*V.card+3*g)*t) hs]
  by_cases ht : C=0
  · have hb : (atStep G s d).card = 0 := by
      change b=0
      rw [ht] at h₁
      nlinarith only [h₁,Nat.zero_le (q*w)]
    have := layer_sum G s d
    rw [running,hb] at this
    rw [hb,show running (fun j => (atStep G j d).card) s = 0 by omega]
    simp
  have hc : 2*C ≤ units k s*q := by
    unfold C q units Pine.factor
    split <;> nlinarith only [Nat.zero_le g]
  exact smooth h₁ hc (Nat.pos_of_ne_zero ht) r (by omega)

def line (v j r g u P : ℕ) :=
  let w := (16*r-64)*v
  up ((r^2*v*v-w)*u+r^2*v*(3*j+2)*g+(w-128)*P) w

private theorem pay_linear {B Y i U : ℕ}
    (hp : P*unit ≤ B*unit+Y*n)
    (hm : (16*r-64)*v*b + 128*P ≤ r^2*v*(v*i+(3*s+2)*g))
    (hg : g*unit ≤ U*n) (hv : 5 ≤ v) (hz : i ≤ Z.card)
    (hi : i*unit ≤ u*n) (hr : 6 ≤ r) :
    (P+b)*unit ≤ (B+Z.card)*unit + line v s r U u Y*n := by
  let w := (16*r-64)*v
  have hw : 128 ≤ w := by
    unfold w
    exact (show 128 ≤ 32*5 by decide).trans (Nat.mul_le_mul (by omega) hv)
  have hw' : w ≤ r^2*v*v := by
    have hx : 16*r-64 ≤ r^2 := by zify [show 64 ≤ 16*r by omega]; nlinarith only [sq_nonneg ((r:ℤ)-8)]
    rw [Nat.mul_assoc (r^2)]
    exact Nat.mul_le_mul hx (by nlinarith only [hv] : v ≤ v*v)
  have hy := Nat.mul_le_mul_right n (up_ge
    (a:=(r^2*v*v-w)*u+r^2*v*(3*s+2)*U+(w-128)*Y) (by omega : 0 < w))
  change (P+b)*unit ≤ (B+Z.card)*unit +
    up ((r^2*v*v-w)*u+r^2*v*(3*s+2)*U+(w-128)*Y) w*n
  apply Nat.le_of_mul_le_mul_left _ (show 0 < w by omega)
  change w*b+128*P ≤ _ at hm
  have hs := Nat.sub_add_cancel hw'
  have ht := Nat.sub_add_cancel hw
  nlinarith only [hy,Nat.mul_le_mul_right unit hm,Nat.mul_le_mul_left (w-128) hp,
    Nat.mul_le_mul_left (r^2*v*(3*s+2)) hg,Nat.mul_le_mul_left (r^2*v*v-w) hi,
    Nat.mul_le_mul_right (w*unit) hz,congrArg (fun t => t*i*unit) hs,
    congrArg (fun t => t*P*unit) ht,congrArg (fun t => t*B*unit) ht,Nat.zero_le (128*B*unit)]

def root (v s g u : ℕ) :=
  up (((v+2)^2-8)*u+(v+2)*(3*s+5)*g) 8

private theorem pay_square {B i U : ℕ}
    (hm : 8*b ≤ (v+2)*((v+2)*i+(3*s+5)*g))
    (hg : g*unit ≤ U*n) (hv : 5 ≤ v) (hz : i ≤ Z.card)
    (hi : i*unit ≤ u*n) :
    b*unit ≤ (B+Z.card)*unit + root v s U u*n := by
  have hy := Nat.mul_le_mul_right n (up_ge
    (a:=((v+2)^2-8)*u+(v+2)*(3*s+5)*U) (by decide : 0 < 8))
  have hs := Nat.sub_add_cancel (show 8 ≤ (v+2)^2 by nlinarith)
  unfold root
  nlinarith only [hy,Nat.mul_le_mul_right unit hm,Nat.mul_le_mul_left ((v+2)*(3*s+5)) hg,
    Nat.mul_le_mul_left ((v+2)^2-8) hi,Nat.mul_le_mul_right (8*unit) hz,
    congrArg (fun t => t*i*unit) hs,Nat.zero_le (8*B*unit)]

def arc (k s g u P : ℕ) :=
  let v := units k s
  min (root v s g u) (min (line v s 6 g u P) (min (line v s 7 g u P) (line v s 8 g u P)))

theorem arcs {B Y U : ℕ} (h : Batch n k s d Z (atStep G s d))
    (hv : ∀ S ∈ atStep G s d, ∃ z ∈ V, z ∈ fringe S)
    (hg : ∀ z, (fans (atStep G s d) z).card ≤ g)
    (hY : running (fun j => (atStep G j d).card) s*unit ≤ B*unit+Y*n)
    (hs : 0 < s) (hz : V.card ≤ Z.card) (hi : V.card*unit ≤ u*n) (hu : g*unit ≤ U*n) :
    running (fun j => (atStep G j d).card) (s+1)*unit ≤
      (B+Z.card)*unit + arc k s U u Y*n := by
  have hh : 5 ≤ units k s := by unfold units Pine.factor; split <;> omega
  have hm (r) (hr : 6 ≤ r) := pay_linear hY (tangent h hv hg r hr) hu hh hz hi hr
  unfold arc
  dsimp only
  simp only [min_mul_of_nonneg _ _ (Nat.zero_le _),← min_add_add_left]
  refine le_min (pay_square (full h hv hg) hu hh hz hi) ?_
  rw [running]
  exact le_min (hm 6 (by decide)) (le_min (hm 7 (by decide)) (hm 8 (by decide)))
end ShortBound.Rise
end
end Conjectures.Erdos272
