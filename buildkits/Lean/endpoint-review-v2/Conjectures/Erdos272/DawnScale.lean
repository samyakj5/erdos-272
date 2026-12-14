module

public import Conjectures.Erdos272.DawnGraph

/-! Separate the cost of exterior points before squaring the point capacities. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Holes.Dawn
variable {n x r m q Δ : ℕ} {A : Family} {a : ℤ}
open ShortBound

private theorem side (hx : x+r=n) (hr : 4*x ≤ n) :
    12*x*n^4 ≤ 8*r*(x*(n+r))^2+6*r*n^2*(x*(n+r)) := by
  have h₁ : 3*n ≤ 4*r := by omega
  have h₂ : 7*n ≤ 4*(n+r) := by omega
  have hs := Nat.mul_le_mul_right (x^2) (Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₂ 2))
  subst n
  linarith only [hs,Nat.zero_le (x^2*(x+r)^3),Nat.zero_le (x^3*(x+r)^2)]

private theorem arithmetic (hx : x+r=n) (hr : 4*x ≤ n)
    (hq : 5*q ≤ 5*r*(n^2-r^2+m)^2+20*r*(n^2-r^2+m)*m+3*r^3*m+3*r*m^2) :
    20*q+12*x*n^4 ≤ r*(6*n^2*(n^2-r^2+2*m)+28*(n^2-r^2+2*m)^2) := by
  have hs := side hx hr
  have he : n^2-r^2=x*(n+r) := by
    have hh : r^2 ≤ n^2 := Nat.pow_le_pow_left (by omega) _
    exact Nat.sub_eq_of_eq_add (by subst n; ring)
  rw [he] at hq ⊢
  subst n
  linarith only [hs,hq,Nat.zero_le (r*m*x*(x+r+r))]

theorem second (h : Atlas n A a) (hr : 4*(exterior n A).card ≤ n) :
    20*(∑ x ∈ board n, (exposed n A x).card^2) ≤
      (region A).card*(6*n^2*deficit n A+28*(deficit n A)^2)+8*(exterior n A).card*n^4 := by
  have he (x : ℤ) (_ : x ∈ exterior n A) : (exposed n A x).card^2 ≤ n^4 :=
    (Nat.pow_le_pow_left (exposed_le n A x) 2).trans_eq (by ring)
  have ht := sum_le_sum he
  rw [sum_const,smul_eq_mul] at ht
  have hh := arithmetic h.cut hr (inside h le_rfl)
  have hd := h.deficit_graph
  have hv := Nat.mul_le_mul_left (region A).card (Nat.add_le_add
    (Nat.mul_le_mul_left (6*n^2) hd) (Nat.mul_le_mul_left 28 (Nat.pow_le_pow_left hd 2)))
  rw [← sum_sdiff h.sub,show board n \ region A = exterior n A from rfl]
  linarith only [ht,hh,hv]

def base (Δ : ℕ) := up (6*Δ*unit+112*Δ^2) 5

def outsidePrice : ℕ := 400000*unit

theorem scaled (h : Atlas n A a) (hr : 4*(exterior n A).card ≤ n)
    (hu : deficit n A*unit ≤ 4*Δ*n^2) :
    (∑ x ∈ board n, (exposed n A x).card^2)*unit^2 ≤
      ((region A).card*base Δ + (exterior n A).card*outsidePrice)*n^4 := by
  have h₁ := Nat.mul_le_mul_right (unit^2) (second h hr)
  have h₂ := Nat.mul_le_mul_left ((region A).card*unit*n^2) hu
  have h₃ := Nat.mul_le_mul_left (region A).card (Nat.pow_le_pow_left hu 2)
  have h₄ := Nat.mul_le_mul_left ((region A).card*n^4)
    (up_ge (a:=6*Δ*unit+112*Δ^2) (by decide : 0 < 5))
  have he : 5*outsidePrice = 2*unit^2 := by decide
  unfold base
  nlinarith only [h₁,h₂,h₃,h₄,congrArg (fun u => u*(exterior n A).card*n^4) he]

end Holes.Dawn
end
end Conjectures.Erdos272
