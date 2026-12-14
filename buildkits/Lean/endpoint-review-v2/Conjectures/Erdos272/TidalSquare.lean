module

public import Conjectures.Erdos272.TidalInterior

/-! A joint second moment for ordinary and step-two progressions. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Tidal
open scoped Classical
open Holes ShortBound
variable {δ n m k t z u L : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


open ShortBound.Dawn (saving)
variable {N Δ β α X J : ℕ} {d : ℤ}

def basic (J z : ℕ) := Mill.momentPart J + 2*z*min unit (6*J)+z*z

theorem basic_bound (h : Atlas m K c) (hj : deficit m K*unit ≤ 4*J*m^2) (z : ℕ) :
    ∑ x ∈ board m, pay m K z x ≤ basic J z*m^5 := by
  have h₁ := Mill.base_moment h hj
  have h₂ := Nat.mul_le_mul_right (2*z*m^2) (ShortBound.total h hj)
  simp_rw [pay,add_sq,sum_add_distrib,sum_const,smul_eq_mul,card_board,
    mul_pow,← sum_mul,← mul_sum,← sum_mul]
  unfold basic
  nlinarith only [h₁,h₂]

theorem half_five (hn : 300 ≤ n) : 32000*(half n)^5 ≤ 1017*n^5 := by
  have he : 600 * half n ≤ 301*n := by unfold half; omega
  have hp := Nat.pow_le_pow_left he 5
  rw [mul_pow,mul_pow] at hp
  omega

def half_cost (J z : ℕ) := up (1017*basic J (z+13334)) 1000

theorem View.half_square (v : View n H K b c) (hn : 300 ≤ n)
    (hj : deficit (half n) K * unit ≤ 4*J*(half n)^2) (z : ℕ) :
    32*(∑ x ∈ board (half n), pay (half n) K (z+13334) x) ≤ half_cost J z*n^5 := by
  have he : 1017*basic J (z+13334) ≤ half_cost J z*1000 := up_ge (by decide)
  have hp := basic_bound v.atlas hj (z+13334)
  nlinarith only [Nat.mul_le_mul_right (n^5) he,Nat.mul_le_mul_left (basic J (z+13334)) (half_five hn),hp]

theorem outside (l : Data n k A G a) (hv : PairRay.RankPrime.total n (k+δ)*unit ≤ u*n^2)
    (ht : t < k) (hc : ∀ x ∈ board n, x ≠ d → 2*mass G (adaptive (k+δ) t) x*unit ≤ L*n^2) :
    (∑ x ∈ exterior n A, debit G (k+δ) t x) + ((exterior n A).erase d).card*(saving u t L*n^4) ≤
      ∑ x ∈ exterior n A, pay n A (2*t*u) x := by
  have he := sum_le_sum (s:=exterior n A) (fun x hx =>
    Tidal.point l hv ht (mem_sdiff.mp hx).1 (hc x (mem_sdiff.mp hx).1))
  have hq : (exterior n A).filter (· ∈ (exterior n A).erase d) = (exterior n A).erase d := by
    rw [filter_mem_eq_inter]
    exact inter_eq_right.mpr (erase_subset ..)
  rw [sum_add_distrib,← sum_filter,hq,sum_const,smul_eq_mul] at he
  exact he

def edges (N β L z : ℕ) :=
  up (β*min (L^2) ((unit+z)^2)) unit + up (3*(unit+z)^2) N

theorem edge_cost (hb : Pine.Band n A α β) (hN : 0 < N) (hn : N ≤ n)
    (hs : (∑ x ∈ exterior n A, debit G (k+δ) t x) +
      ((exterior n A).erase d).card*(saving u t L*n^4) ≤ ∑ x ∈ exterior n A, pay n A (2*t*u) x) :
    (∑ x ∈ exterior n A, debit G (k+δ) t x) + 2*((unit+2*t*u)^2*n^4) ≤
      edges N β L (2*t*u)*n^5 := by
  let z := 2*t*u
  let X := (unit+z)^2
  let e := saving u t L
  let Y := min (L^2) X
  have ha : X = e+Y := by unfold e Y X z saving; omega
  have he : (exterior n A).card ≤ ((exterior n A).erase d).card+1 := by
    rw [card_erase_eq_ite]
    split <;> omega
  have hu := sum_le_sum (s:=exterior n A) (fun x _ => pay_le n A z x)
  rw [sum_const,smul_eq_mul] at hu
  have ht : (exterior n A).card*Y ≤ up (β*Y) unit*n := by
    apply mul_cancel unit_pos
    nlinarith only [Nat.mul_le_mul_right n (up_ge (a:=β*Y) unit_pos),Nat.mul_le_mul_right Y hb.high]
  have hw : 3*X ≤ up (3*X) N*n := (up_ge hN).trans (Nat.mul_le_mul_left _ hn)
  change (∑ x ∈ exterior n A, debit G (k+δ) t x) + 2*(X*n^4) ≤ (up (β*Y) unit + up (3*X) N)*n^5
  change (∑ x ∈ exterior n A, pay n A z x) ≤ (exterior n A).card*(X*n^4) at hu
  change (∑ x ∈ exterior n A, debit G (k+δ) t x) + ((exterior n A).erase d).card*(e*n^4) ≤
    ∑ x ∈ exterior n A, pay n A z x at hs
  have hx : e ≤ X := by omega
  nlinarith only [hs,hu,Nat.mul_le_mul_right (n^4) ht,Nat.mul_le_mul_right (n^4) hw,
    Nat.mul_le_mul_right (e*n^4) he,congrArg (fun x => (exterior n A).card*x*n^4) ha,
    Nat.mul_le_mul_right (n^4) hx]

end Tidal


end
end Conjectures.Erdos272
