module

public import Conjectures.Erdos272.ReduceClippedRow

/-! Counting pure exterior extensions and missing orders. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

theorem ticket_one (hf : Good G) (hxy : x < y) (n t u p : ℕ) (b : Bool) :
    ∑ S ∈ G, ticket S x y n t u p b ≤
      min t (spanRoom n x y b/((y-x).natAbs/u*p)) := by
  let r := (y-x).natAbs/u*p
  have hh : (G.filter (fun S => Outer S x y r p b)).card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨hs,hS⟩ := mem_filter.mp hs
    obtain ⟨ht,hT⟩ := mem_filter.mp ht
    exact Outer.unique hf hs ht hxy hS hT
  unfold ticket
  simp only [← sum_filter,sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hh).trans_eq (one_mul _)

def rayLimit (t L v : ℕ) := min (2*t) (L/(2*v))

theorem ticket_both (hf : Good G) (hxy : x < y) (hx : x ∈ board n) (hy : y ∈ board n)
    (t u : ℕ) (hp : p ∈ u.primeFactors) :
    (∑ b : Bool, ∑ S ∈ G, ticket S x y n t u p b) ≤
      rayLimit t (n-(y-x).natAbs) ((y-x).natAbs/u) := by
  have hv := (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 := ticket_one hf hxy n t u p true
  have h2 := ticket_one hf hxy n t u p false
  rw [Fintype.sum_bool]
  unfold rayLimit
  apply le_min
  · omega
  let r := (y-x).natAbs/u
  have he : spanRoom n x y true + spanRoom n x y false ≤ n-(y-x).natAbs := by
    have := mem_board.mp hx
    have := mem_board.mp hy
    simp only [spanRoom,Bool.false_eq_true,↓reduceIte]
    omega
  by_cases hr : r=0
  · change (y-x).natAbs/u = 0 at hr
    simp only [hr,zero_mul,Nat.div_zero,min_zero] at h1 h2
    rw [hr,mul_zero,Nat.div_zero]
    omega
  have hg : 2*r ≤ r*p := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hv
  have hd : spanRoom n x y true/(r*p) + spanRoom n x y false/(r*p) ≤
      (spanRoom n x y true + spanRoom n x y false)/(r*p) := Nat.div_add_div_le_add_div
  have hi := (Nat.div_le_div_right he).trans (Nat.div_le_div_left hg (by omega : 0 < 2*r))
  apply le_trans _ (hd.trans hi)
  exact Nat.add_le_add (h1.trans (min_le_right ..)) (h2.trans (min_le_right ..))

theorem pure_total (hf : Good G) (hxy : x < y) (hx : x ∈ board n) (hy : y ∈ board n)
    (t : ℕ) :
    ∑ S ∈ G, outerCost G S x y n t ≤
      ∑ u ∈ orders G x y, u.primeFactors.card *
        rayLimit t (n-(y-x).natAbs) ((y-x).natAbs/u) := by
  unfold outerCost
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  rw [sum_comm]
  have hm (p : ℕ) (hp : p ∈ u.primeFactors) :
      (∑ S ∈ G, ∑ b : Bool, ticket S x y n t u p b) ≤
        rayLimit t (n-(y-x).natAbs) ((y-x).natAbs/u) := by
    rw [sum_comm]
    exact ticket_both hf hxy hx hy t u hp
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hm

def missingFee (t k : ℕ) := if 2 ≤ k then t else 0

theorem nonpure_total (hf : Good G) (hxy : x < y) (t : ℕ) :
    (∑ S ∈ G, if ∃ r, Hole S x y r then t else 0) ≤
      ∑ u ∈ (y-x).natAbs.divisors, missingFee t u.primeFactors.card := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  have hl : (G.filter (fun S => ∃ r, Hole S x y r)).card ≤
      ∑ u ∈ g.divisors, (holes G x y (g/u)).card := by
    apply count_cover
    intro S hs
    obtain ⟨hs,r,hr⟩ := mem_filter.mp hs
    refine ⟨g/r,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hr.dv,hg⟩,
      mem_filter.mpr ⟨hs,?_⟩⟩
    rwa [Nat.div_div_self hr.dv hg]
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply (Nat.mul_le_mul_right t hl).trans
  rw [sum_mul]
  apply sum_le_sum
  intro u hu
  have h := holes_bound hf hxy (g/u)
  rw [show (y-x).natAbs = g from rfl,Nat.div_div_self (Nat.dvd_of_mem_divisors hu) hg] at h
  exact (Nat.mul_le_mul_right t h).trans_eq (by unfold missingFee; split <;> simp)


end PairRay


end
end Conjectures.Erdos272
