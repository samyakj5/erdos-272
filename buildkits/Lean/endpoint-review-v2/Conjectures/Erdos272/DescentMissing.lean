module

public import Conjectures.Erdos272.DescentOccupied

/-! Use spare totient credit at order u to pay for a missing order 2u. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n m i j : ℕ} {S T B A W : Block} {F G : Family} {b : Bool}

variable {L : ℕ}

def missing (G : Family) (x y : ℤ) :=
  (y-x).natAbs.divisors.filter fun u => ∃ S ∈ G, Hole S x y ((y-x).natAbs/u)

theorem missing_spec (hxy : x < y) (hu : u ∈ missing G x y) :
    u ∈ (y-x).natAbs.divisors ∧ 2 ≤ u.primeFactors.card ∧
      (2 ∣ u → u/2 ∈ orders G x y) := by
  obtain ⟨hu,S,hs,hS⟩ := mem_filter.mp hu
  have hd := Nat.dvd_of_mem_divisors hu
  have h0 := Nat.pos_of_mem_divisors hu
  have he := Nat.div_div_self hd (show (y-x).natAbs ≠ 0 by omega)
  have hm := hS.many
  rw [he] at hm
  refine ⟨hu,hm,?_⟩
  intro hd'
  have ht : u ≠ 2 := by
    rintro rfl
    rw [Nat.prime_two.primeFactors,card_singleton] at hm
    omega
  have hv := dvd_trans (Nat.div_dvd_of_dvd hd') hd
  have hp : 2 ∈ ((y-x).natAbs/((y-x).natAbs/u)).primeFactors := by
    rw [he]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd',h0.ne'⟩
  have hi : (y-x).natAbs/(u/2) = (y-x).natAbs/u*2 := by
    apply Nat.mul_right_cancel (show 0 < u/2 by omega)
    rw [Nat.div_mul_cancel hv,mul_assoc,Nat.mul_div_cancel' hd',Nat.div_mul_cancel hd]
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv,by omega⟩,by omega,S,hs,hi.symm ▸ hS.present 2 hp⟩

theorem missing_disjoint (hf : Good G) (hxy : x < y) :
    Disjoint (missing G x y) (orders G x y) := by
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨_,S,hs,hS⟩ := mem_filter.mp hu
  obtain ⟨_,_,T,ht,hT⟩ := mem_filter.mp hv
  exact SharpClip.no_join hf hs ht hxy hS hT

theorem missing_count (hf : Good G) (hxy : x < y) (t : ℕ) :
    (∑ S ∈ G, if ∃ r, Hole S x y r then t else 0) ≤ ∑ _ ∈ missing G x y, t := by
  rw [← sum_filter,sum_const,smul_eq_mul,sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  apply count_cert (fun S u => Hole S x y ((y-x).natAbs/u))
  · intro S hs
    obtain ⟨hs,r,hr⟩ := mem_filter.mp hs
    have h0 : (y-x).natAbs ≠ 0 := by omega
    have hd := Nat.div_dvd_of_dvd hr.dv
    have he : Hole S x y ((y-x).natAbs/((y-x).natAbs/r)) := by
      rwa [Nat.div_div_self hr.dv h0]
    exact ⟨(y-x).natAbs/r,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,h0⟩,S,hs,he⟩,he⟩
  exact fun _ hs _ ht _ _ ha hb => Hole.unique hf (mem_filter.mp hs).1
    (mem_filter.mp ht).1 hxy ha hb

def spare (t L g u : ℕ) := u.totient - cost t L g u
def credit (t L g u : ℕ) := if 2 ∣ u then spare t L g (u/2) else 0
def charge (t L g u : ℕ) :=
  max (missingFee t u.primeFactors.card - credit t L g u) (cost t L g u - u.totient)
def total (t L g : ℕ) := ∑ u ∈ g.divisors, charge t L g u

theorem credit_bound (G : Family) (hxy : x < y) (t L g : ℕ) :
    (∑ u ∈ missing G x y, credit t L g u) ≤ ∑ u ∈ orders G x y, spare t L g u := by
  let W := (missing G x y).filter fun u => 2 ∣ u
  have hs : W.image (fun u => u/2) ⊆ orders G x y := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact (missing_spec hxy (mem_filter.mp hu).1).2.2 (mem_filter.mp hu).2
  have hin : Set.InjOn (fun u => u/2) W := by
    intro u hu v hv he
    change u/2 = v/2 at he
    have hd := (mem_filter.mp hu).2
    have hd' := (mem_filter.mp hv).2
    omega
  apply le_trans _ (sum_le_sum_of_subset hs)
  rw [sum_image hin]
  unfold W
  rw [sum_filter]
  exact le_rfl

theorem balance (hf : Good G) (hxy : x < y) (t L : ℕ) :
    (∑ u ∈ orders G x y, cost t L (y-x).natAbs u) +
      (∑ S ∈ G, if ∃ r, Hole S x y r then t else 0) ≤
      total t L (y-x).natAbs + (∑ u ∈ orders G x y, u.totient) := by
  let g := (y-x).natAbs
  have hs : missing G x y ∪ orders G x y ⊆ g.divisors := union_subset
    (filter_subset ..) (filter_subset ..)
  have hu := sum_le_sum_of_subset (f:=charge t L g) hs
  rw [sum_union (missing_disjoint hf hxy)] at hu
  have hi := sum_le_sum (s:=missing G x y) (fun u h =>
    show t ≤ charge t L g u + credit t L g u by
      have hm := (missing_spec hxy h).2.1
      unfold charge missingFee
      rw [ite_eq_left hm]
      omega)
  have hj := sum_le_sum (s:=orders G x y) (fun u _ =>
    show cost t L g u + spare t L g u ≤ charge t L g u + u.totient by
      unfold charge spare
      omega)
  rw [sum_add_distrib] at hi
  rw [sum_add_distrib,sum_add_distrib] at hj
  have hm := missing_count hf hxy t
  have hc := credit_bound G hxy t L g
  change (∑ u ∈ orders G x y, cost t L g u) + _ ≤ (∑ u ∈ g.divisors, charge t L g u) + _
  omega

end PairRay.DescentArm
end
end Conjectures.Erdos272
