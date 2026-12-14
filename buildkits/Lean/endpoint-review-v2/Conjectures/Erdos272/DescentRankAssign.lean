module

public import Conjectures.Erdos272.DescentRankGap

/-! Assigning exceptional partners to a bounded progression order. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Rank
open scoped Classical
open PairRay.Descent (claims claims_bound amount amount_comm)
variable {n k r : ℕ} {S : Block} {F : Family} {x y : ℤ}

def orders (k : ℕ) (x y : ℤ) :=
  (y-x).natAbs.divisors.filter fun r => 2*((y-x).natAbs/r) < k

theorem assigned (hxy : x < y) (hs : S ∈ F) (hx : x ∈ S) (hy : y ∈ S)
    (h : ¬ AP (reach S x y)) (he : rank S x y < k) :
    ∃ r ∈ orders k x y, ∃ p ∈ r.primeFactors, S ∈ claims F x y r p := by
  have hg : (y-x).natAbs ≠ 0 := by omega
  rcases certificates hxy hx hy h with ⟨r,hr⟩ | ⟨r,p,b,hp⟩
  · have hpp : ∃ p ∈ ((y-x).natAbs/r).primeFactors, ∃ q ∈ ((y-x).natAbs/r).primeFactors, q < p := by
      obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hr.many
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨q,hq,p,hp,h⟩
      exact ⟨p,hp,q,hq,h⟩
    obtain ⟨p,hp,q,hq,hpq⟩ := hpp
    have hd := (hr.present p hp).dvd
    have hlt := Nat.mul_lt_mul_of_pos_left hpq (Nat.pos_of_dvd_of_pos hr.dv (by omega))
    have hb := (rank_bound hxy (hr.present p hp) (hr.present q hq) hlt).trans_lt he
    refine ⟨r*p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hg⟩,hb⟩,p,Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,dvd_mul_left ..,
        (Nat.pos_of_dvd_of_pos hd (by omega)).ne'⟩,mem_union_left _ ?_⟩
    rw [Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hp).pos]
    exact mem_filter.mpr ⟨hs,hr⟩
  have hr := Nat.pos_of_dvd_of_pos hp.dv (show 0 < (y-x).natAbs by omega)
  have hd := Nat.div_lt_self hr (Nat.prime_of_mem_primeFactors hp.prime).one_lt
  have hray := subray hp.inner (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp.prime)) hp.dv hr
  have hb := (rank_bound hxy hray hp.inner hd).trans_lt he
  refine ⟨r,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hp.dv,hg⟩,hb⟩,p,hp.prime,mem_union_right _ ?_⟩
  cases b
  · exact mem_union_left _ (mem_filter.mpr ⟨hs,hp⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hs,hp⟩)

def lineCost (n k : ℕ) (x y : ℤ) :=
  ∑ r ∈ orders k x y, r.primeFactors.card * amount n r x y

theorem exceptional_lt (hf : Good F) (hb : Inside n F) (hx : Star F x) (hy : Star F y)
    (hxy : x < y) :
    (F.filter fun S => ¬ AP (reach S x y) ∧ rank S x y < k).card ≤ lineCost n k x y := by
  let U := (orders k x y).sigma Nat.primeFactors
  have h₁ : (F.filter fun S => ¬ AP (reach S x y) ∧ rank S x y < k).card ≤
      ∑ i ∈ U, (claims F x y i.1 i.2).card := by
    apply count_cover
    intro S hs
    obtain ⟨hs,h,he⟩ := mem_filter.mp hs
    obtain ⟨r,hr,p,hp,ha⟩ := assigned hxy hs (hx hs) (hy hs) h he
    exact ⟨⟨r,p⟩,mem_sigma.mpr ⟨hr,hp⟩,ha⟩
  apply h₁.trans
  unfold U
  rw [lineCost,sum_sigma]
  apply sum_le_sum
  intro r hr
  have hd := Nat.dvd_of_mem_divisors (mem_filter.mp hr).1
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=r.primeFactors)
    (fun _ hp => claims_bound hf hb hxy hd hp)

theorem exceptional (hf : Good F) (hb : Inside n F) (hx : Star F x) (hy : Star F y)
    (hxy : x ≠ y) :
    (F.filter fun S => ¬ AP (neighbours S x y) ∧ rank S x y < k).card ≤ lineCost n k x y := by
  change (F.filter fun S => ¬ AP (reach S x y) ∧ rank S x y < k).card ≤ _
  rcases lt_or_gt_of_ne hxy with h|h
  · exact exceptional_lt hf hb hx hy h
  simp_rw [reach_comm _ x y,rank_comm _ x y]
  have he : lineCost n k x y = lineCost n k y x := by
    simp_rw [lineCost,orders,amount_comm n _ x y,show (y-x).natAbs=(x-y).natAbs by omega]
  rw [he]
  exact exceptional_lt hf hb hy hx h

end PairRay.Rank
end
end Conjectures.Erdos272
