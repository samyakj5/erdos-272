module

public import Conjectures.Erdos272.Rise

/-! The neighbors of a vertex are independent, saving a degree-product term at every edge. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Holes.Crest
open ShortBound
open scoped Classical
variable {n r b L u v X z : ℕ} {A : Family} {a x y : ℤ}

theorem ends (h : Atlas n A a) (hx : x ∈ region A) (hy : y ∈ adjacent A x) :
    deg A x + deg A y ≤ (region A).card := by
  have hs : adjacent A x ∪ adjacent A y ⊆ region A := union_subset (filter_subset ..) (filter_subset ..)
  have hd : Disjoint (adjacent A x) (adjacent A y) := by
    apply disjoint_left.mpr
    intro z hz ht
    exact h.triangle_free hx hy hz (mem_filter.mp ht).2
  have hw := card_le_card hs
  rw [card_union_of_disjoint hd] at hw
  exact hw

theorem tangent (hu : u+v ≤ r) (hx : X ≤ r) (hs : 4*r^2+3*X^2 ≤ 8*r*X+6*b) :
    degreeCost r u + degreeCost r v ≤
      8*r*(u*v)+6*b*(u+v)+2*X^2*(2*r-X) := by
  unfold degreeCost
  zify [show u ≤ 2*r by omega,show v ≤ 2*r by omega,show X ≤ 2*r by omega] at hu hx hs ⊢
  have h₁ := mul_nonneg (sq_nonneg ((u:ℤ)+v-X))
    (show (0:ℤ) ≤ 4*r-2*X-(u+v) by omega)
  nlinarith only [h₁,mul_nonneg (sub_nonneg.mpr hs) (show (0:ℤ) ≤ u+v by positivity),
    show (0:ℤ) ≤ (u+v)*u*v by positivity]

theorem scaled (hu : u+v ≤ r) (hx : X ≤ r*L)
    (hs : 4*(r*L)^2+3*X^2 ≤ 8*(r*L)*X+6*(b*L)) :
    L^3*degreeCost r u + L^3*degreeCost r v ≤
      8*r*L^3*(u*v)+6*b*L^2*(u+v)+2*X^2*(2*r*L-X) := by
  have hr : u*L+v*L ≤ r*L := by rw [← add_mul]; exact Nat.mul_le_mul_right _ hu
  have hh := tangent hr hx hs
  unfold degreeCost at hh ⊢
  rw [← mul_assoc 2 r,← Nat.sub_mul,← Nat.sub_mul] at hh
  nlinarith only [hh]

theorem total (h : Atlas n A a) (hx : X ≤ (region A).card*L)
    (hs : 4*((region A).card*L)^2+3*X^2 ≤ 8*((region A).card*L)*X+6*(b*L)) :
    L^3*(∑ x ∈ region A, (deg A x*(2*(region A).card-deg A x))^2) ≤
      4*(region A).card*L^3*(∑ x ∈ region A, deg A x*around A x) +
      6*b*L^2*(∑ x ∈ region A, (deg A x)^2) +
      X^2*(2*(region A).card*L-X)*(graph A).card := by
  let r := (region A).card
  let f (p : Pair) := L^3*degreeCost r (deg A p.1)
  let g (p : Pair) := deg A p.1
  have he (p : Pair) (hp : p ∈ graph A) :
      f p + f p.swap ≤ 8*r*L^3*(deg A p.1*deg A p.2) +
       6*b*L^2*(g p+g p.swap)+2*X^2*(2*r*L-X) := by
    obtain ⟨hx',hy,hh⟩ := mem_graph.mp hp
    exact scaled (ends h hx' (mem_filter.mpr ⟨hy,hh⟩)) hx hs
  have ht := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,graph_flip A f,sum_const,
    smul_eq_mul] at ht
  have h₁ : ∑ p ∈ graph A, f p =
      L^3*(∑ x ∈ region A, (deg A x*(2*r-deg A x))^2) := by
    rw [graph_sum,mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [f,sum_const,smul_eq_mul,degreeCost,deg]
    ring
  have h₂ : ∑ p ∈ graph A, g p = ∑ x ∈ region A, (deg A x)^2 := by
    rw [graph_sum]
    simp only [g,sum_const,smul_eq_mul,deg,sq]
  have h₃ : (∑ p ∈ graph A, deg A p.1*deg A p.2) = ∑ x ∈ region A, deg A x*around A x := by
    rw [graph_sum]
    simp only [around,mul_sum]
  rw [h₁,← mul_sum,← mul_sum,sum_add_distrib,graph_flip A g,h₂,h₃] at ht
  unfold r at ht
  linarith only [ht]

end Holes.Crest
end
end Conjectures.Erdos272
