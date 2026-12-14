module

public import Conjectures.Erdos272.CrestRebate

/-! Retain labels from preceding steps when applying the joint bound. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Crest
open Holes CloseRows
open scoped Classical
variable {n k d s t g N M H Δ lo hi u : ℕ} {x a : ℤ} {A F G : Family} {S T Z V : Block}

open Pine (units)
variable {b C P v Q r : ℕ}
def line (v j r g u P c : ℕ) :=
  let w := (16*r-64)*v
  up ((r^2*v*v-w)*u+r^2*v*(3*j+2)*g+(w-128)*P-128*c) w

private theorem pay_linear {B Y i U L m : ℕ}
    (hp : P*unit ≤ B*unit+Y*n) (h₀ : L*n ≤ B*unit)
    (h₁ : P ≤ m*B + running earlier s*g) (h₂ : 5 ≤ m)
    (hm : (16*r-64)*v*b + 128*P ≤ r^2*v*(v*i+(3*s+2)*g))
    (hg : g*unit ≤ U*n) (hv : 5 ≤ v) (hz : i ≤ Z.card)
    (hi : i*unit ≤ u*n) (hr : 6 ≤ r) :
    (P+b)*unit ≤ (B+Z.card)*unit + line v s r U u Y (credit m s U Y L)*n := by
  let w := (16*r-64)*v
  have hw : 160 ≤ w := by
    unfold w
    exact (show 160 ≤ 32*5 by decide).trans (Nat.mul_le_mul (by omega) hv)
  have hw' : w ≤ r^2*v*v := by
    have hx : 16*r-64 ≤ r^2 := by zify [show 64 ≤ 16*r by omega]; nlinarith only [sq_nonneg ((r:ℤ)-8)]
    rw [Nat.mul_assoc (r^2)]
    exact Nat.mul_le_mul hx (by nlinarith only [hv] : v ≤ v*v)
  let c := credit m s U Y L
  have hv' := rebate h₂ hw hp h₀ h₁ hg
  have ha : (r^2*v*v-w)*u+r^2*v*(3*s+2)*U+(w-128)*Y ≤ line v s r U u Y c*w + 128*c :=
    Nat.sub_le_iff_le_add.mp (up_ge (show 0 < w by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < w by omega)
  change w*b+128*P ≤ _ at hm
  have hs := Nat.sub_add_cancel hw'
  have ht := Nat.sub_add_cancel (show 128 ≤ w by omega)
  unfold c at ha
  nlinarith only [Nat.mul_le_mul_right n ha,Nat.mul_le_mul_right unit hm,hv',
    Nat.mul_le_mul_left (r^2*v*(3*s+2)) hg,Nat.mul_le_mul_left (r^2*v*v-w) hi,
    Nat.mul_le_mul_right (w*unit) hz,congrArg (fun t => t*i*unit) hs,
    congrArg (fun t => t*P*unit) ht]

def root (v s g u L : ℕ) :=
  up (((v+2)^2-8)*u+(v+2)*(3*s+5)*g-8*L) 8

private theorem pay_square {B i U L : ℕ} (h₀ : L*n ≤ B*unit)
    (hm : 8*b ≤ (v+2)*((v+2)*i+(3*s+5)*g))
    (hg : g*unit ≤ U*n) (hv : 5 ≤ v) (hz : i ≤ Z.card)
    (hi : i*unit ≤ u*n) :
    b*unit ≤ (B+Z.card)*unit + root v s U u L*n := by
  have hy : ((v+2)^2-8)*u+(v+2)*(3*s+5)*U ≤ root v s U u L*8+8*L :=
    Nat.sub_le_iff_le_add.mp (up_ge (by decide : 0 < 8))
  have hs := Nat.sub_add_cancel (show 8 ≤ (v+2)^2 by nlinarith)
  nlinarith only [Nat.mul_le_mul_right n hy,Nat.mul_le_mul_right unit hm,
    Nat.mul_le_mul_left ((v+2)*(3*s+5)) hg,Nat.mul_le_mul_left ((v+2)^2-8) hi,
    Nat.mul_le_mul_right (8*unit) hz,congrArg (fun t => t*i*unit) hs,h₀]

def arc (k s g u P L : ℕ) :=
  let v := units k s
  let c := credit (max 5 (rate k s)) s g P L
  min (root v s g u L) (min (line v s 6 g u P c) (min (line v s 7 g u P c) (line v s 8 g u P c)))

theorem arcs {B Y U L : ℕ} (h : Batch n k s d Z (atStep G s d))
    (hv : ∀ S ∈ atStep G s d, ∃ z ∈ V, z ∈ fringe S)
    (hg : ∀ z, (fans (atStep G s d) z).card ≤ g)
    (hY : running (fun j => (atStep G j d).card) s*unit ≤ B*unit+Y*n)
    (h₀ : L*n ≤ B*unit)
    (h₁ : running (fun j => (atStep G j d).card) s ≤ rate k s*B+running earlier s*g)
    (hs : 0 < s) (hz : V.card ≤ Z.card) (hi : V.card*unit ≤ u*n) (hu : g*unit ≤ U*n) :
    running (fun j => (atStep G j d).card) (s+1)*unit ≤
      (B+Z.card)*unit + arc k s U u Y L*n := by
  have hh : 5 ≤ units k s := by unfold units Pine.factor; split <;> omega
  have h₂ : 5 ≤ max 5 (rate k s) := le_max_left ..
  have h₁ := h₁.trans (Nat.add_le_add_right (Nat.mul_le_mul_right B (le_max_right 5 _)) _)
  have hm (r) (hr : 6 ≤ r) := pay_linear hY h₀ h₁ h₂ (Rise.tangent h hv hg r hr) hu hh hz hi hr
  unfold arc
  dsimp only
  simp only [min_mul_of_nonneg _ _ (Nat.zero_le _),← min_add_add_left]
  refine le_min (pay_square h₀ (Rise.full h hv hg) hu hh hz hi) ?_
  rw [running]
  exact le_min (hm 6 (by decide)) (le_min (hm 7 (by decide)) (hm 8 (by decide)))
end ShortBound.Crest
end
end Conjectures.Erdos272
