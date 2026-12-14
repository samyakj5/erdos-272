module

public import Conjectures.Erdos272.DescentArms

/-! The primitive exterior payments and the interior totient payments are disjoint. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n m i j : ℕ} {S T B A W : Block} {F G : Family} {b : Bool}

def bonus (A : Block) (x y : ℤ) (b : Bool) (u p : ℕ) :=
  let r := (y-x).natAbs/u*p
  if pick r = p then paid A x y r b else ∅

theorem bonus_in (hz : z ∈ bonus A x y b u p) :
    z ∈ side A x y b ∧ (y-x).natAbs/u*p = Nat.gcd (y-x).natAbs (z-foot x y b).natAbs ∧
    pick ((y-x).natAbs/u*p) = p := by
  simp only [bonus] at hz
  split at hz
  next hp => exact ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.symm,hp⟩
  simp at hz

theorem bonus_total (G : Family) (A : Block) (hxy : x < y) (b : Bool) :
    ∑ u ∈ orders G x y, ∑ p ∈ u.primeFactors, (bonus A x y b u p).card ≤
      (side A x y b).card := by
  rw [sum_sigma' (f:=fun u p => (bonus A x y b u p).card)]
  refine count_disjoint (A:=(orders G x y).sigma Nat.primeFactors) (B:=side A x y b)
    (fun i : (Σ _ : ℕ, ℕ) => bonus A x y b i.1 i.2) ?_ ?_
  · intro i _ z hz
    exact (bonus_in hz).1
  rintro ⟨u,p⟩ hu ⟨v,q⟩ hv z hz hz'
  obtain ⟨hu,hp⟩ := mem_sigma.mp hu
  obtain ⟨hv,_⟩ := mem_sigma.mp hv
  obtain ⟨_,he,hp'⟩ := bonus_in hz
  obtain ⟨_,he',hq'⟩ := bonus_in hz'
  have hm : (y-x).natAbs/u*p = (y-x).natAbs/v*q := he.trans he'.symm
  have hpq : p = q := hp'.symm.trans ((congrArg pick hm).trans hq')
  subst q
  have hd := Nat.mul_right_cancel (Nat.pos_of_mem_primeFactors hp) hm
  have hn : (y-x).natAbs ≠ 0 := by omega
  change u ∈ orders G x y at hu
  change v ∈ orders G x y at hv
  have huv : u = v := by
    rw [← Nat.div_div_self (order_dvd hu) hn,hd,Nat.div_div_self (order_dvd hv) hn]
  subst v
  rfl

def price (t L g d p : ℕ) :=
  let r := d*p
  if pick r = p then min (SharpClip.limit t p L d) (2*debt t (g/r))
  else SharpClip.limit t p L d

def cost (t L g u : ℕ) := ∑ p ∈ u.primeFactors, price t L g (g/u) p

theorem ticket_one (hf : Good G) (hxy : x < y) (n t u p : ℕ) (b : Bool) :
    ∑ S ∈ G, ticket G S x y n t u p b ≤
      debt t ((y-x).natAbs/((y-x).natAbs/u*p)) +
        (paid (occupied G x y) x y ((y-x).natAbs/u*p) b).card := by
  let r := (y-x).natAbs/u*p
  have hh : (G.filter (fun S => Outer S x y r p b)).card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨hs,hS⟩ := mem_filter.mp hs
    obtain ⟨ht,hT⟩ := mem_filter.mp ht
    exact Outer.unique hf hs ht hxy hS hT
  unfold ticket
  simp only [← sum_filter,sum_const,smul_eq_mul]
  exact ((Nat.mul_le_mul_right _ hh).trans_eq (one_mul _)).trans (min_le_right ..)

theorem both (hf : Good G) (hxy : x < y) (hx : x ∈ board n) (hy : y ∈ board n)
    (t u : ℕ) (hp : p ∈ u.primeFactors) :
    (∑ b : Bool, ∑ S ∈ G, ticket G S x y n t u p b) ≤
      price t (n-(y-x).natAbs) (y-x).natAbs ((y-x).natAbs/u) p +
      (bonus (occupied G x y) x y false u p).card +
      (bonus (occupied G x y) x y true u p).card := by
  have ho := SharpClip.ticket_both hf hxy hx hy t u hp
  have he : (∑ b : Bool, ∑ S ∈ G, ticket G S x y n t u p b) ≤
      SharpClip.limit t p (n-(y-x).natAbs) ((y-x).natAbs/u) := by
    apply le_trans _ ho
    apply sum_le_sum
    intro b _
    apply sum_le_sum
    intro S _
    simp only [ticket,PairRay.ticket]
    split
    · exact min_le_left ..
    exact le_rfl
  have hl := ticket_one hf hxy n t u p false
  have hr := ticket_one hf hxy n t u p true
  rw [Fintype.sum_bool] at he ⊢
  simp only [price,bonus]
  split_ifs <;> omega

theorem exterior (hf : Good G) (hxy : x < y) (hx : x ∈ board n) (hy : y ∈ board n)
    (t : ℕ) :
    (∑ S ∈ G, outerCost G S x y n t) + (∑ u ∈ orders G x y, u.totient) ≤
      (∑ u ∈ orders G x y, cost t (n-(y-x).natAbs) (y-x).natAbs u) +
      (occupied G x y).card := by
  let A := occupied G x y
  have hb := bonus_total G A hxy false
  have hb' := bonus_total G A hxy true
  have hr := count_regions A hxy
  have hi : ∑ u ∈ orders G x y, u.totient ≤ (interior A x y).card := by
    let H := G.image (fun S => reach S x y)
    have hA : OffBoard H A x y := by
      intro S hs z hz _ _
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
      exact mem_biUnion.mpr ⟨T,ht,hz⟩
    have hs : orders G x y ⊆ orders H x y := by
      intro u hu
      obtain ⟨h1,h2,S,hs,hj⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨h1,h2,_,mem_image_of_mem _ hs,join_reach hj hj⟩
    exact (sum_le_sum_of_subset hs).trans (interior_count hxy hA)
  have hh (u : ℕ) (_ : u ∈ orders G x y) :
      (∑ S ∈ G, ∑ p ∈ u.primeFactors, ∑ b : Bool, ticket G S x y n t u p b) ≤
        cost t (n-(y-x).natAbs) (y-x).natAbs u +
        (∑ p ∈ u.primeFactors, (bonus A x y false u p).card) +
        (∑ p ∈ u.primeFactors, (bonus A x y true u p).card) := by
    unfold cost
    rw [sum_comm,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    rw [sum_comm]
    exact both hf hxy hx hy t u hp
  have hw := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib] at hw
  unfold outerCost
  rw [sum_comm]
  change _ ≤ _ + A.card
  omega

end PairRay.DescentArm
end
end Conjectures.Erdos272
