module

public import Conjectures.Erdos272.CrestQuota

/-! A concave upper bound on the shifted mass of the covered region. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Crest
open Holes
open scoped Classical
variable {n N M α β Δ z k t r m C X Y q b u L : ℕ} {F A G : Family} {a c : ℤ}

def value (C M : ℕ) :=
  let t := min M (C/3)
  C^2+3*t^2+(2*C-6*t)*M

theorem parabola (hb : b + q = C*n^2) (hq : q ≤ M*n^2) :
    b^2+4*b*q ≤ value C M*n^4 := by
  let t := min M (C/3)
  have ht : 3*t ≤ C := by
    have : t ≤ C/3 := min_le_right ..
    omega
  have hq' := Nat.mul_le_mul_left (2*C-6*t) hq
  have h₁ : b^2+4*b*q+3*q^2 = C^2*n^4 + 2*C*n^2*q := by
    nlinarith only [congrArg (fun t => t^2) hb,congrArg (fun t => 2*t*q) hb]
  have h₂ : 2*t*n^2*q ≤ t^2*n^4+q^2 := by
    zify
    nlinarith only [sq_nonneg ((t:ℤ)*n^2-q)]
  change _ ≤ (C^2+3*t^2+(2*C-6*t)*M)*n^4
  nlinarith only [h₁,h₂,Nat.mul_le_mul_right (n^2) hq',
    congrArg (fun a => a*q*n^2) (Nat.sub_add_cancel (show 6*t ≤ 2*C by omega))]

def main (C M X : ℕ) :=
  value C M + up (2*X^2*M) unit

def adjust (M X : ℕ) := X^3*M/unit^2

theorem price (hx : X*n ≤ r*unit) (hm : m*unit ≤ M*n^2) (hb : b+m*unit=C*n^2)
    (hq : unit*q ≤ r*unit*b^2+4*r*b*unit^2*m+(X*n)^2*(2*r*unit-X*n)*m) :
    q+adjust M X*n^5 ≤ r*main C M X*n^4 := by
  have hh := parabola hb hm
  have h₁ := Nat.mul_le_mul_left ((X*n)^2*(2*r*unit-X*n)) hm
  have h₂ := Nat.sub_add_cancel (show X*n ≤ 2*r*unit by rw [mul_assoc]; omega)
  have h₃ : adjust M X*unit^2 ≤ X^3*M := Nat.div_mul_le_self .. 
  have h₄ := up_ge (a:=2*X^2*M) unit_pos
  apply mul_cancel (show 0 < unit^2 by have := unit_pos; positivity)
  unfold main
  nlinarith only [Nat.mul_le_mul_left unit hq,
    Nat.mul_le_mul_left (r*unit^2) hh,h₁,
    congrArg (fun a => a*X^2*M*n^4) h₂,Nat.mul_le_mul_right (n^5) h₃,
    Nat.mul_le_mul_right (r*unit*n^4) h₄]

theorem inside (h : Atlas n A a) (hb : Pine.Band n A α β)
    (hu : deficit n A*unit ≤ 4*Δ*n^2) (hc : GoodArc (4*Δ+z) (cap Δ α) α β X) :
    (∑ x ∈ region A, ((exposed n A x).card*unit+z*n^2)^2)+
      adjust (cap Δ α) X*n^5 ≤
    (region A).card*main (4*Δ+z) (cap Δ α) X*n^4 := by
  have hr : (region A).card*unit ≤ (unit-α)*n := by
    rw [Nat.sub_mul]
    apply Nat.le_sub_of_add_le
    nlinarith only [hb.low,congrArg (fun t => t*unit) h.cut]
  have hx : X*n ≤ (region A).card*unit := by
    nlinarith only [hb.high,congrArg (fun t => t*unit) h.cut,Nat.mul_le_mul_right n hc.2.1]
  have hm := budget h hb hu (by have := hc.1;have := hc.2.1;omega)
  let b := (4*Δ+z)*n^2-(graph A).card*unit
  have hv : (n^2-(region A).card^2+(graph A).card)*unit+z*n^2 ≤ b := by
    apply Nat.le_sub_of_add_le
    nlinarith only [miss h hu]
  have he : b+(graph A).card*unit = (4*Δ+z)*n^2 :=
    Nat.sub_add_cancel (hm.trans (Nat.mul_le_mul_right _ hc.2.2.1))
  exact price hx hm he (Holes.Crest.inside h hx (tangent hc hx hr hm) hv)
end ShortBound.Crest
end
end Conjectures.Erdos272
