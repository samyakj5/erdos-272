module

public import Conjectures.Erdos272.CrestGraph

/-! A shifted second moment inside the region covered by ordinary intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Holes.Crest
open ShortBound
open scoped Classical
variable {n r b L u v X z : ℕ} {A : Family} {a x y : ℤ}

private theorem point {p w d q : ℕ}
    (hw : w+r*d ≤ q) (hq : q+d^2=2*r*d) (hp : p+2*L*w ≤ b+L*q) :
    p^2+2*L*b*d^2+4*b*L*w+4*L^2*r*d*w ≤ b^2+4*r*b*L*d+L^2*q^2 := by
  zify at hw hq hp ⊢
  have hv := mul_nonneg (sub_nonneg.mpr hp) (show (0:ℤ) ≤ (b+L*q)-(2*L*w)+p by omega)
  nlinarith only [hv,mul_nonneg (show (0:ℤ) ≤ 4*L^2*w by positivity) (sub_nonneg.mpr hw),
    congrArg (fun t => 2*(L:ℤ)*b*t) hq]

theorem bound (h : Atlas n A a) (hx : x ∈ region A)
    (hb : (n^2-(region A).card^2+(graph A).card)*L+z ≤ b) :
    ((exposed n A x).card*L+z)^2+2*L*b*(deg A x)^2+4*b*L*around A x+
        4*L^2*(region A).card*(deg A x*around A x) ≤
      b^2+4*(region A).card*b*L*deg A x+L^2*(deg A x*(2*(region A).card-deg A x))^2 := by
  let r := (region A).card
  let d := deg A x
  have hdeg : d ≤ r := deg_inside A _
  have hv : (visible A x).card + d = r :=
    card_sdiff_add_card_eq_card (show adjacent A x ⊆ region A from filter_subset ..)
  have ht : d*(2*r-d)+d^2 = 2*r*d := by
    linarith only [congrArg (fun t => d*t) (Nat.sub_add_cancel (show d ≤ 2*r by omega))]
  have hw : around A x + r*d ≤ d*(2*r-d) := by
    have hh := sum_le_sum (s:=adjacent A x) (fun y hy => ends h hx hy)
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
    change d*d+around A x ≤ d*r at hh
    linarith only [ht,hh]
  have hs : (exposed n A x).card + 2*around A x ≤
      (n^2-r^2+(graph A).card)+d*(2*r-d) := by
    have ht' : r^2 ≤ n^2 := Nat.pow_le_pow_left h.size 2
    nlinarith only [ht,congrArg (fun t => t^2) hv,
      congrArg (fun t => t*d) hv,h.exposed_around hx,Nat.sub_add_cancel ht']
  have hp : (exposed n A x).card*L+z+2*L*around A x ≤ b+L*(d*(2*r-d)) := by
    unfold r at *
    linarith only [Nat.mul_le_mul_right L hs,hb]
  simpa only [mul_assoc] using point hw ht hp

theorem inside (h : Atlas n A a) (hx : X ≤ (region A).card*L)
    (hs : 4*((region A).card*L)^2+3*X^2 ≤ 8*((region A).card*L)*X+6*(b*L))
    (hb : (n^2-(region A).card^2+(graph A).card)*L+z ≤ b) :
    L*(∑ x ∈ region A, ((exposed n A x).card*L+z)^2) ≤
      (region A).card*L*b^2+4*(region A).card*b*L^2*(graph A).card+
        X^2*(2*(region A).card*L-X)*(graph A).card := by
  have hh := sum_le_sum (fun _ hx => bound h hx hb)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,smul_eq_mul,← mul_sum,← mul_sum,← mul_sum,← mul_sum,← mul_sum,around_sum,deg_sum] at hh
  linarith only [Nat.mul_le_mul_left L hh,total h hx hs]

end Holes.Crest
end
end Conjectures.Erdos272
