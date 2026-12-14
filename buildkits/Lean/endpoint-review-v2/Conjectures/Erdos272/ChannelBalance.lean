module

public import Conjectures.Erdos272.ChannelBounds

/-! Interior obligations and exterior payments for one prescribed pair. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
open scoped Classical
open ShortBound
variable {x y z : ℤ} {n m t d u v p q g r : ℕ} {S T W : Block} {F G : Family} {b : Bool}


variable {w : Block → Slot → Block} {i : Slot} {A : Block}
open DescentArm (paid missing)
theorem closed (hf : Good G) (hxy : x < y)
    (hi : i ∈ slots (y-x).natAbs) :
    present G x y i.1 + absent G x y i.1 ≤ present G x y (i.1/i.2) := by
  obtain ⟨hu,hp⟩ := mem_slots.mp hi
  have hd := Nat.dvd_of_mem_divisors hu
  have hp' := Nat.dvd_of_mem_primeFactors hp
  have hv := dvd_trans (Nat.div_dvd_of_dvd hp') hd
  have hg : (y-x).natAbs ≠ 0 := by omega
  have h₀ := Nat.pos_of_dvd_of_pos hv (Nat.pos_of_ne_zero hg)
  have h₁ : 1 < i.1 := lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).one_lt
    (Nat.le_of_dvd (Nat.pos_of_mem_divisors hu) hp')
  have he := scale hg hd hp'
  have lower (hs : i.1 ∈ orders G x y ∨ i.1 ∈ missing G x y) :
      i.1/i.2=1 ∨ i.1/i.2 ∈ orders G x y := by
    by_cases hq : i.1/i.2=1
    · exact .inl hq
    right
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv,hg⟩,by omega,?_⟩
    rcases hs with hs|hs
    · obtain ⟨_,_,S,hS,hj⟩ := mem_filter.mp hs
      exact ⟨S,hS,subray hj (by rw [he]; exact dvd_mul_right ..)
        (Nat.div_dvd_of_dvd hv) (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hv) (Nat.pos_of_ne_zero hg))⟩
    obtain ⟨_,S,hS,ha⟩ := mem_filter.mp hs
    have hp'' : i.2 ∈ ((y-x).natAbs/((y-x).natAbs/i.1)).primeFactors := by
      rw [Nat.div_div_self hd hg]
      exact hp
    exact ⟨S,hS,he.symm ▸ ha.present i.2 hp''⟩
  have hd' : i.1 ∈ missing G x y → i.1 ∉ orders G x y := fun h => disjoint_left.mp (DescentArm.missing_disjoint hf hxy) h
  unfold present absent
  by_cases h₁' : i.1 ∈ orders G x y
  · have ho := lower (.inl h₁')
    simp [h₁',show i.1 ∉ missing G x y from fun h => hd' h h₁',ho]
  by_cases h₂' : i.1 ∈ missing G x y
  · have ho := lower (.inr h₂')
    simp [h₁',h₂',ho,h₁.ne']
  simp [h₁',h₂',h₁.ne']

theorem interior_total (hxy : x < y) :
    (∑ u ∈ (y-x).natAbs.divisors, seats u * present G x y u) ≤
      (interior (occupied G x y) x y).card := by
  let f := fun u : ℕ => if u ∈ orders G x y then u.totient else 0
  have he (u : ℕ) : seats u * present G x y u = f u := by
    by_cases hu : u ∈ orders G x y
    · simp [seats,present,f,hu,(order_lt hu).ne']
    simp only [seats,present,f,hu,or_false,↓reduceIte]
    split <;> simp
  simp_rw [he]
  unfold f
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show
      orders G x y ⊆ (y-x).natAbs.divisors from filter_subset ..)]
  let H := G.image (fun S => reach S x y)
  have hA : OffBoard H (occupied G x y) x y := by
    intro S hs z hz _ _
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
    exact mem_biUnion.mpr ⟨T,ht,hz⟩
  have hs : orders G x y ⊆ orders H x y := by
    intro u hu
    obtain ⟨h1,h2,S,hs,hj⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨h1,h2,_,mem_image_of_mem _ hs,join_reach hj hj⟩
  exact (sum_le_sum_of_subset hs).trans (interior_count hxy hA)

theorem side_total (A : Block) (hxy : x < y) (b : Bool) :
    (∑ u ∈ (y-x).natAbs.divisors, (paid A x y ((y-x).natAbs/u) b).card) ≤ (side A x y b).card := by
  apply count_disjoint (fun u => paid A x y ((y-x).natAbs/u) b)
  · exact fun _ _ => filter_subset ..
  intro u hu v hv z hzu hzv
  have h := (mem_filter.mp hzu).2.symm.trans (mem_filter.mp hzv).2
  have hg : (y-x).natAbs ≠ 0 := by omega
  calc
    u = (y-x).natAbs/((y-x).natAbs/u) := (Nat.div_div_self (Nat.dvd_of_mem_divisors hu) hg).symm
    _ = (y-x).natAbs/((y-x).natAbs/v) := by rw [h]
    _ = v := Nat.div_div_self (Nat.dvd_of_mem_divisors hv) hg

theorem resources (hxy : x < y) :
    (∑ u ∈ (y-x).natAbs.divisors, seats u * present G x y u) +
      (∑ u ∈ (y-x).natAbs.divisors, (classAt (occupied G x y) x y u).card) ≤
        (occupied G x y).card := by
  simp_rw [class_size _ hxy]
  rw [sum_add_distrib]
  have hi := interior_total (G:=G) hxy
  have hl := side_total (occupied G x y) hxy false
  have hr := side_total (occupied G x y) hxy true
  have hh := count_regions (occupied G x y) hxy
  omega

theorem dues (hf : Good G) (hxy : x < y) (hw : ∀ S ∈ G, Row x y t S (w S)) :
    massSum G t ≤ (∑ S ∈ G, (privateSet S x y).card) +
      (∑ i ∈ slots (y-x).natAbs, (collect G w i).card) +
        (∑ u ∈ (y-x).natAbs.divisors, t * absent G x y u) := by
  have h₁ := sum_le_sum (s:=G) (fun S hs => (hw S hs).pay)
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s:=G) (t:=slots (y-x).natAbs)] at h₁
  apply h₁.trans
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    exact le_of_eq (sum_congr rfl fun i hi => (collect_card hf hxy hw hi).symm)
  apply (DescentArm.missing_count hf hxy t).trans
  simp only [absent,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show
      missing G x y ⊆ (y-x).natAbs.divisors from filter_subset ..),sum_const,smul_eq_mul]

end PairRay.Channel

end
end Conjectures.Erdos272
