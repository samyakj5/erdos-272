module

public import Conjectures.Erdos272.BasinSeparate

/-! The initial label allowance is usable also in the simultaneous column count. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


variable {v b g C R W L Y X : ℕ}

def numerator (d s v b q : ℕ) :=
  let K := (2*s+3)^2
  let j := min K (8*d)
  (K-j)*b + j*(2+q)+K*(s*v)

theorem shift_base :
    (2*s+3)^2*(min b (Z.card/d+2+q)+s*v) ≤ 8*Z.card+numerator d s v b q := by
  let K := (2*s+3)^2
  let j := min K (8*d)
  let m := min b (Z.card/d+2+q)
  have h₁ : (K-j)*m ≤ (K-j)*b := Nat.mul_le_mul_left _ (min_le_left ..)
  have h₂ : j*m ≤ j*(Z.card/d+2+q) := Nat.mul_le_mul_left _ (min_le_right ..)
  have h₃ : j*(Z.card/d) ≤ 8*Z.card := (Nat.mul_le_mul_right _ (min_le_right ..)).trans
    ((mul_assoc ..).le.trans (Nat.mul_le_mul_left 8 (Nat.mul_div_le _ _)))
  have h₄ : K-j+j=K := Nat.sub_add_cancel (min_le_left ..)
  change K*(m+s*v) ≤ 8*Z.card+((K-j)*b+j*(2+q)+K*(s*v))
  nlinarith only [h₁,h₂,h₃,congrArg (fun a => a*m) h₄]

def paySmall (N d s v b q X L : ℕ) :=
  up (up (numerator d s v b q*unit) N + 2*(s+1)^2*X - 8*L) 8

def payLarge (N s b X C : ℕ) :=
  C + up (up ((2*s+1)^2*b*unit) N + 2*(s+1)^2*X) 8

theorem jointSmall (hN : 0 < N) (hn : N ≤ n)
    (he : 8*W ≤ (2*s+3)^2*(min b (Z.card/d+2+q)+s*v) + 2*(s+1)^2*g)
    (hg : g*unit ≤ X*n) (hl : L*n ≤ Y*unit) :
    W*unit ≤ (Y+Z.card)*unit + paySmall N d s v b q X L*n := by
  have hy : numerator d s v b q*unit ≤ up (numerator d s v b q*unit) N*n :=
    (up_ge hN).trans (Nat.mul_le_mul_left _ hn)
  have hp : up (numerator d s v b q*unit) N + 2*(s+1)^2*X ≤
      paySmall N d s v b q X L*8 + 8*L :=
    Nat.sub_le_iff_le_add.mp (up_ge (by decide : 0 < 8))
  have hm := he.trans (Nat.add_le_add_right shift_base _)
  nlinarith only [Nat.mul_le_mul_right n hp,hy,Nat.mul_le_mul_right unit hm,
    Nat.mul_le_mul_left (2*(s+1)^2) hg,Nat.mul_le_mul_left 8 hl]

theorem jointLarge (hN : 0 < N) (hn : N ≤ n)
    (he : 8*W ≤ (2*s+1)^2*b + 2*(s+1)^2*g)
    (hg : g*unit ≤ X*n) (hc : R*unit ≤ Y*unit+C*n) :
    (W+R)*unit ≤ Y*unit + payLarge N s b X C*n := by
  have hy : (2*s+1)^2*b*unit ≤ up ((2*s+1)^2*b*unit) N*n :=
    (up_ge hN).trans (Nat.mul_le_mul_left _ hn)
  have hp := up_ge (a:=up ((2*s+1)^2*b*unit) N+2*(s+1)^2*X) (by decide : 0 < 8)
  unfold payLarge
  nlinarith only [Nat.mul_le_mul_right n hp,hy,Nat.mul_le_mul_right unit he,
    Nat.mul_le_mul_left (2*(s+1)^2) hg,Nat.mul_le_mul_left 8 hc]

theorem payBoth (h : Batch n k s d Z (atStep G s d))
    (hg : ∀ z, (fans (atStep G s d) z).card ≤ g)
    (hv : ∀ x z, (fans (column (atStep G s d) d x) z).card ≤ v)
    (hw : ∀ x y, (touch (column (atStep G s d) d x) (Z ∩ stripe n d y)).card ≤ b)
    (hw' : ∀ x y, (touch (column (atStep G s d) d x) (Z ∩ stripe n d y)).card ≤ Z.card/d+2+q)
    (hN : 0 < N) (hn : N ≤ n) (hx : g*unit ≤ X*n) (hl : L*n ≤ Y*unit)
    (hc : ∀ x, running (fun j => (column (atStep G j d) d x).card) (s+1)*unit ≤
      (Y+Z.card)*unit+C*n) :
    running (fun j => (atStep G j d).card) (s+1)*unit ≤ (Y+Z.card)*unit +
      max (paySmall N d s v b q X L) (payLarge N s b X C)*n := by
  have hh := divide h hg hv (fun x y => le_min (hw x y) (hw' x y))
  rcases hh with ht|⟨x,ht⟩
  · exact (jointSmall hN hn ht hx hl).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right n (le_max_left ..)) _)
  have he := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left ..)) _)
  rw [← split_sum G (s+1) d x]
  exact (jointLarge hN hn he hx (hc x)).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right n (le_max_right ..)) _)

end ShortBound.Basin

end
end Conjectures.Erdos272
