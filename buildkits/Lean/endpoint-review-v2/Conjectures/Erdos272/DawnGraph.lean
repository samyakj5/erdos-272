module

public import Conjectures.Erdos272.PineCrownChain

/-! A cubic envelope for the two endpoint degrees of an uncovered edge. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


open scoped Classical
namespace Holes.Dawn
variable {n u v b : ℕ} {A : Family} {a x : ℤ}

theorem endpoint (hu : u ≤ n) (hv : v ≤ n) :
    5*(degreeCost n u + degreeCost n v) ≤ 6*n^3 + 30*n*(u*v) := by
  unfold degreeCost
  zify [show u ≤ 2*n by omega,show v ≤ 2*n by omega] at hu hv ⊢
  have hn : 0 ≤ (n:ℤ) := by positivity
  have hw : (u:ℤ)+v ≤ 2*n := by omega
  by_cases hs : 2*(n:ℤ) ≤ 3*(u+v)
  · have h₁ := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ (u:ℤ)*v by positivity)
    have h₂ := mul_nonneg (sq_nonneg (3*((u:ℤ)+v)-2*n))
      (show 0 ≤ 8*(n:ℤ)-3*(u+v) by omega)
    linarith only [h₁,h₂,show 0 ≤ (n:ℤ)^3 by positivity]
  have h₁ := mul_nonneg (sq_nonneg ((u:ℤ)-v)) (show 0 ≤ 2*(n:ℤ)-3*(u+v) by omega)
  have h₂ := mul_nonneg (sq_nonneg ((u:ℤ)+v)) (show 0 ≤ 2*(n:ℤ)-3*(u+v) by omega)
  have h₃ := mul_nonneg hn (sq_nonneg (5*((u:ℤ)+v)-3*n))
  linarith only [h₁,h₂,h₃]

theorem product (h : Atlas n A a) :
    2*(∑ p ∈ graph A, deg A p.1*deg A p.2) ≤ (graph A).card^2 := by
  have ht (x : ℤ) (hx : x ∈ region A) : 2*around A x ≤ (graph A).card := by
    have hs : leftHidden A x ∪ rightHidden A x ⊆ graph A :=
      union_subset (filter_subset ..) (filter_subset ..)
    have hd : Disjoint (leftHidden A x) (rightHidden A x) := by
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      exact h.triangle_free hx hl (mem_filter.mp hq).2 (mem_graph.mp hp).2.2
    have hw := card_le_card hs
    rw [card_union_of_disjoint hd,left_count,right_count,← two_mul] at hw
    exact hw
  rw [graph_sum,mul_sum]
  have hh := sum_le_sum (s:=region A) (fun x hx => Nat.mul_le_mul_left (deg A x) (ht x hx))
  rw [← sum_mul,deg_sum,← sq] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro x _
  change 2*(∑ y ∈ adjacent A x, deg A x * deg A y) ≤ _
  rw [← mul_sum,around,mul_left_comm]

theorem internal (h : Atlas n A a) :
    10*(∑ x ∈ region A, (deg A x*(2*(region A).card-deg A x))^2) ≤
       6*(region A).card^3*(graph A).card + 15*(region A).card*(graph A).card^2 := by
  let f (p : Pair) := degreeCost (region A).card (deg A p.1)
  have ht (p : Pair) (_ : p ∈ graph A) :
      5*(f p + f p.swap) ≤ 6*(region A).card^3 + 30*(region A).card*(deg A p.1*deg A p.2) :=
    endpoint (deg_inside A _) (deg_inside A _)
  have hh := sum_le_sum ht
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,graph_flip A f,sum_const,
    smul_eq_mul,← mul_sum] at hh
  have hw : ∑ p ∈ graph A, f p = ∑ x ∈ region A, (deg A x*(2*(region A).card-deg A x))^2 := by
    rw [graph_sum]
    apply sum_congr rfl
    intro x _
    simp only [f,sum_const,smul_eq_mul,degreeCost,deg]
    ring
  rw [hw] at hh
  linarith only [hh,Nat.mul_le_mul_left (15*(region A).card) (product h)]

theorem corrected (h : Atlas n A a) (hb : (graph A).card ≤ b) :
    5*(∑ x ∈ region A, (deg A x*(2*(region A).card-deg A x))^2) ≤
      3*(region A).card^3*(graph A).card + 3*(region A).card*(graph A).card^2 +
      30*b*(∑ x ∈ region A, (deg A x)^2) := by
  let r := (region A).card
  let m := (graph A).card
  let Q := ∑ x ∈ region A, (deg A x)^2
  by_cases hh : 3*r*m ≤ 20*Q
  · have h₁ := Nat.mul_le_mul_left (3*m) hh
    have h₂ := Nat.mul_le_mul_right (60*Q) hb
    unfold r m Q at h₁
    unfold Q at h₂
    linarith only [h₁,h₂,internal h]
  have h₁ := Nat.mul_le_mul_right (r^2) (le_of_not_ge hh)
  have h₂ : 0 ≤ 3*r*m^2 := Nat.zero_le _
  have h₃ : 0 ≤ 30*b*Q := Nat.zero_le _
  unfold r m Q at h₁
  unfold r m at h₂
  unfold Q at h₃
  linarith only [h₁,h₂,h₃,degree_coarse A]

theorem inside (h : Atlas n A a) (hb : n^2-(region A).card^2+(graph A).card ≤ b) :
    5*(∑ x ∈ region A, (exposed n A x).card^2) ≤
    5*(region A).card*b^2 + 20*(region A).card*b*(graph A).card +
      3*(region A).card^3*(graph A).card + 3*(region A).card*(graph A).card^2 := by
  have hs := sum_le_sum (fun _ hx => h.point_corrected hx hb)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum,← mul_sum,← mul_sum,around_sum,deg_sum] at hs
  linarith only [hs,corrected h (b:=b) (by omega)]

end Holes.Dawn
end
end Conjectures.Erdos272
