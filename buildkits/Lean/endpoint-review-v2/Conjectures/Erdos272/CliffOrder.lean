module

public import Conjectures.Erdos272.CliffRow

/-! A missing ray requires two complete proper subrays with all their common points removed. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Cliff
open scoped Classical
open Rank (early rank)
variable {n m N M k t p q i j v d e g r s a b : ℕ}
variable {F G : Family} {S T U V B C : Block} {x y z w : ℤ}

open RankPrime (ray ray_sub ray_size)
theorem overlap (x : ℤ) (j : ℕ) (hr : 0 < r) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    (ray x (r*p) (j*q) ∩ ray x (r*q) (j*p)).card ≤ j := by
  have hsub : ray x (r*p) (j*q) ∩ ray x (r*q) (j*p) ⊆ ray x (r*p*q) j := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨l,_,he⟩ := mem_image.mp hb
    obtain ⟨hi,hj⟩ := mem_Icc.mp hi
    have h₁ : l*(r*q) = i*(r*p) := Int.ofNat_inj.mp (add_left_cancel he)
    have h₂ : l*q = i*p := by
      apply Nat.eq_of_mul_eq_mul_left hr
      linarith only [h₁]
    have h₃ : q ∣ i*p := by rw [← h₂]; exact dvd_mul_left ..
    have h₄ : ¬ q ∣ p := fun hh => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hh).symm
    obtain ⟨a,rfl⟩ := (hq.dvd_mul.mp h₃).resolve_right h₄
    have hlo : 1 ≤ a := Nat.pos_of_mul_pos_left hi
    have hhi : a ≤ j := by
      rw [mul_comm q] at hj
      exact Nat.le_of_mul_le_mul_right hj hq.pos
    exact mem_image.mpr ⟨a,mem_Icc.mpr ⟨hlo,hhi⟩,by ring⟩
  exact (card_le_card hsub).trans_eq (ray_size _ _ (Nat.mul_pos (Nat.mul_pos hr hp.pos) hq.pos))

def holeFlag (k i p : ℕ) : Prop :=
  ∃ q ∈ Icc 2 (p-1), q.Prime ∧ q ∣ i ∧ i+(i/q)*(p-1) < k

theorem holeRank (hxy : x < y) (hr : 0 < r) (hp : p.Prime) (hq : q.Prime)
    (hne : q < p) (ha : joins S x y (r*p)) (hb : joins S x y (r*q))
    (hk : rank S x y < k) :
    holeFlag k ((y-x).natAbs/(r*p)) p := by
  let u := (y-x).natAbs/(r*p)
  let v := (y-x).natAbs/(r*q)
  have h1 : u*(r*p) = (y-x).natAbs := Nat.div_mul_cancel ha.dvd
  have h2 : v*(r*q) = (y-x).natAbs := Nat.div_mul_cancel hb.dvd
  have h3 : v*q = u*p := by
    apply Nat.eq_of_mul_eq_mul_left hr
    linarith only [h1,h2]
  have h4 : q ∣ u*p := by rw [← h3]; exact dvd_mul_left ..
  have hd : q ∣ u := (hq.dvd_mul.mp h4).resolve_right
    (fun h => hne.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  let j := u/q
  have h₁ : j*q = u := Nat.div_mul_cancel hd
  have h₂ : j*p = v := Nat.eq_of_mul_eq_mul_right hq.pos
    (by rw [mul_right_comm,h₁,← h3])
  have hu := (card_le_card (union_subset (ray_sub hxy ha h1.le) (ray_sub hxy hb h2.le))).trans
    (card_insert_le ..)
  change (ray x (r*p) u ∪ ray x (r*q) v).card ≤ rank S x y at hu
  have hc := card_union_add_card_inter (ray x (r*p) u) (ray x (r*q) v)
  rw [ray_size _ _ (join_pos ha),ray_size _ _ (join_pos hb)] at hc
  have hi := overlap x j hr hp hq hne.ne'
  rw [h₁,h₂] at hi
  refine ⟨q,mem_Icc.mpr ⟨hq.two_le,by omega⟩,hq,hd,?_⟩
  change u+j*(p-1)<k
  have hh : j*(p-1)+j = v := by
    rw [← h₂,Nat.mul_sub_left_distrib,mul_one,Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_right j hp.pos
  omega

theorem holeSlot (hxy : x < y) (h : Hole S x y d) (hk : rank S x y < k) :
    ∃ r ∈ Rank.orders k x y, ∃ p ∈ r.primeFactors,
      Hole S x y (r/p) ∧ holeFlag k ((y-x).natAbs/r) p := by
  obtain ⟨p,hp,q,hq,hpq⟩ : ∃ p ∈ ((y-x).natAbs/d).primeFactors,
      ∃ q ∈ ((y-x).natAbs/d).primeFactors, q < p := by
    obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp h.many
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨q,hq,p,hp,h⟩
    exact ⟨p,hp,q,hq,h⟩
  have hd := (h.present p hp).dvd
  have hr := Nat.pos_of_dvd_of_pos h.dv (show 0 < (y-x).natAbs by omega)
  have ha := Nat.mul_lt_mul_of_pos_left hpq hr
  have hg : (y-x).natAbs ≠ 0 := by omega
  have hb := (Rank.rank_bound hxy (h.present p hp) (h.present q hq) ha).trans_lt hk
  have h₁ := Nat.prime_of_mem_primeFactors hp
  refine ⟨d*p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hg⟩,hb⟩,p,Nat.mem_primeFactors.mpr
    ⟨h₁,dvd_mul_left ..,(Nat.mul_pos hr h₁.pos).ne'⟩,?_,holeRank hxy hr h₁
      (Nat.prime_of_mem_primeFactors hq) hpq (h.present p hp) (h.present q hq) hk⟩
  rwa [Nat.mul_div_cancel _ h₁.pos]

end PairRay.Cliff

end
end Conjectures.Erdos272
