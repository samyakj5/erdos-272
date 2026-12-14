module

public import Conjectures.Erdos272.CliffAdaptive
public import Conjectures.Erdos272.TidalEstimate
public import Conjectures.Erdos272.TidalMoment

/-! Use the capped charges on both projections of the ordinary board. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Tidal

open Holes ShortBound
open scoped Classical
variable {δ n m k t z u L N M p Δ β α X J : ℕ} {A G F H K : Family} {a b c d x y w : ℤ} {S T D : Block}

open ShortBound.Dawn

theorem cliff_point (l : Data n k A G a)
    (hv : PairRay.Cliff.Budget n (k+δ) t u)
    (ht : t < k) (hx : x ∈ board n)
    (hh : x ≠ c → 2*mass G (adaptive (k+δ) t) x*unit ≤ L*n^2) :
    (2*mass G (adaptive (k+δ) t) x*unit)^2 +
      (if x ∈ (exterior n A).erase c then saving u t L*n^4 else 0) ≤
      ((exposed n A x).card*unit + 2*t*u*n^2)^2 := by
  have h₁ := hv.admit l.good l.inside subset_union_right (fun _ hi => (l.atlas.line hi).ap)
    subset_union_left (fun _ hs => l.big hs) ht hx
  have h₂ : 2*mass G (adaptive (k+δ) t) x*unit ≤ (exposed n A x).card*unit+2*t*u*n^2 := by
    nlinarith only [h₁]
  by_cases he : x ∈ (exterior n A).erase c ∧ L^2 ≤ (unit+2*t*u)^2
  · rw [ite_eq_left he.1,exposed_full (mem_erase.mp he.1).2]
    have hp := Nat.pow_le_pow_left (hh (mem_erase.mp he.1).1) 2
    have hu' : saving u t L + L^2 = (unit+2*t*u)^2 := Nat.sub_add_cancel he.2
    nlinarith only [hp,congrArg (fun b => b*n^4) hu']
  have he' : (if x ∈ (exterior n A).erase c then saving u t L*n^4 else 0) = 0 := by
    split
    next hm =>
      rw [saving,Nat.sub_eq_zero_of_le (le_of_not_ge (fun h => he ⟨hm,h⟩)),zero_mul]
    rfl
  rw [he',add_zero]
  exact Nat.pow_le_pow_left h₂ 2

theorem cliff_debit (l : Data n k A G a)
    (hv : PairRay.Cliff.Budget n (k+δ) t u)
    (ht : t < k) (hx : x ∈ board n) :
    debit G (k+δ) t x ≤ pay n A (2*t*u) x := by
  have h₁ := hv.admit l.good l.inside subset_union_right (fun _ hi => (l.atlas.line hi).ap)
    subset_union_left (fun _ hs => l.big hs) ht hx
  apply Nat.pow_le_pow_left
  nlinarith only [h₁]

theorem View.cliff_joint (v : View n H K b c) (l : Data n k A G a)
    (hg : Good (G ∪ (A ∪ H))) (hi : Inside n (G ∪ (A ∪ H)))
    (hp : ∀ T ∈ H, AP T) (hn : 300 ≤ n)
    (hv : PairRay.Cliff.Budget n (k+δ) t u)
    (ht : t < k) (hx : x ∈ panel n b) :
    4*debit G (k+δ) t x ≤ 3*pay n A (2*t*u) x+16*pay (half n) K (2*t*u+13334) (project b x) := by
  have h₁ := hv.admit hg hi subset_union_right
    (fun T hi => (mem_union.mp hi).elim (fun h => (l.atlas.line h).ap) (hp T))
    subset_union_left (fun _ hs => l.big hs) ht (mem_filter.mp hx).1
  apply discount
  nlinarith only [h₁,
    Nat.mul_le_mul_right unit (v.fill l.atlas (mem_filter.mp hx).2),supplement hn (2*t*u)]

theorem View.cliff_interior (v : View n H K b c) (l : Data n k A G a)
    (hg : Good (G ∪ (A ∪ H))) (hi : Inside n (G ∪ (A ∪ H)))
    (hp : ∀ T ∈ H, AP T) (hn : 300 ≤ n)
    (hv : PairRay.Cliff.Budget n (k+δ) t u)
    (ht : t < k) :
    8*(∑ x ∈ region A, debit G (k+δ) t x) ≤
      7*(∑ x ∈ region A, pay n A (2*t*u) x)+2*((unit+2*t*u)^2*n^4)+
      32*(∑ x ∈ board (half n), pay (half n) K (2*t*u+13334) x) := by
  have he := panel_sum l.atlas b (pay n A (2*t*u)) (fun x _ => pay_le n A _ x)
    (fun x => Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right unit
      (card_le_card (round_exposed l.atlas))) _) 2)
  refine (combine (region A) (region A ∩ panel n b) inter_subset_left
    (debit G (k+δ) t) (pay n A (2*t*u)) (fun x => pay (half n) K (2*t*u+13334) (project b x)) _
    (fun _ hx => cliff_debit l hv ht (l.atlas.sub hx))
    (fun _ hx => v.cliff_joint l hg hi hp hn hv ht (mem_inter.mp hx).2) he).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 32 (v.sum_projection inter_subset_right _)) _

theorem cliff_outside (l : Data n k A G a) (hv : PairRay.Cliff.Budget n (k+δ) t u)
    (ht : t < k) (hc : ∀ x ∈ board n, x ≠ d → 2*mass G (adaptive (k+δ) t) x*unit ≤ L*n^2) :
    (∑ x ∈ exterior n A, debit G (k+δ) t x) + ((exterior n A).erase d).card*(saving u t L*n^4) ≤
      ∑ x ∈ exterior n A, pay n A (2*t*u) x := by
  have he := sum_le_sum (s:=exterior n A) (fun x hx =>
    Tidal.cliff_point l hv ht (mem_sdiff.mp hx).1 (hc x (mem_sdiff.mp hx).1))
  have hq : (exterior n A).filter (· ∈ (exterior n A).erase d) = (exterior n A).erase d := by
    rw [filter_mem_eq_inter]
    exact inter_eq_right.mpr (erase_subset ..)
  rw [sum_add_distrib,← sum_filter,hq,sum_const,smul_eq_mul] at he
  exact he

end Tidal

end
end Conjectures.Erdos272
