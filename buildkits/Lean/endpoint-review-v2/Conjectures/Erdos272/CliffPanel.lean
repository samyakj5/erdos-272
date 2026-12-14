module

public import Conjectures.Erdos272.CliffCharges

/-! Sum the partner charges as two oriented lists on each progression through the fixed root. -/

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

open Rank (localGrid local_sub)
open CloseRows (mem_stripe)
def baseFee (n k t r p : ℕ) (x y : ℤ) :=
  cost k t ((y-x).natAbs/r) (left r (min x y)) (right n r (max x y)) p

def fee (n k t : ℕ) (x y : ℤ) :=
  ∑ r ∈ Rank.orders k x y, ∑ p ∈ r.primeFactors, baseFee n k t r p x y

theorem fee_bound (hf : Good G) (hb : Inside n G) (hxy : x ≠ y)
    (hx : Star G x) (hy : Star G y) (hk : ∀ S ∈ G, rank S x y < k) :
    (∑ S ∈ G, loss S x y t) ≤ fee n k t x y := by
  have lt {x y : ℤ} (hxy : x < y) (hx : Star G x) (hy : Star G y)
      (hk : ∀ S ∈ G, rank S x y < k) :
      (∑ S ∈ G, loss S x y t) ≤ fee n k t x y := by
    have h := sum_le_sum (s:=G) (fun S hS => covered (t:=t) hxy (hx hS) (hy hS) (hb hS) (hk S hS))
    apply h.trans
    rw [sum_comm]
    apply sum_le_sum
    intro r _
    rw [sum_comm]
    apply sum_le_sum
    intro p _
    rw [baseFee,min_eq_left hxy.le,max_eq_right hxy.le]
    exact charged hf hxy hk
  rcases lt_or_gt_of_ne hxy with he|he
  · exact lt he hx hy hk
  have hw := lt he hy hx (by intro S hS;rw [Rank.rank_comm];exact hk S hS)
  have hs (S) (hS : S ∈ G) : loss S x y t = loss S y x t := by
    rw [loss,loss,extra_comm (hx hS) (hy hS)]
  rw [sum_congr rfl hs]
  apply hw.trans
  simp only [fee,Rank.orders,baseFee,min_comm y x,max_comm y x,
    show (x-y).natAbs = (y-x).natAbs by omega,le_refl]

def panel (k t p a b : ℕ) :=
  ∑ i ∈ Icc 1 (min b ((k-1)/2)), cost k t i a (b-i) p

theorem orientation (hr : 0 < r) (hU : U ⊆ localGrid n k r x)
    (hs : ∀ y ∈ U, (if v=0 then x < y else y < x))
    (ha : a = if v=0 then left r x else right n r x)
    (hb : b = if v=0 then right n r x else left r x) (t p : ℕ) :
    (∑ y ∈ U, baseFee n k t r p x y) ≤ panel k t p a b := by
  let f (y : ℤ) := (y-x).natAbs/r
  have ext (y) (hy : y ∈ U) : f y*r=(y-x).natAbs := by
    have hd := (mem_stripe.mp (mem_erase.mp (local_sub _ _ _ _ (hU hy))).2).2
    exact Nat.div_mul_cancel (Int.natCast_dvd.mp hd)
  have inj : Set.InjOn f U := by
    intro y hy z hz h
    have h₁ := ext y hy
    have h₂ := ext z hz
    have h₃ := hs y hy
    have h₄ := hs z hz
    rw [h] at h₁
    split at h₃ <;> simp_all only [↓reduceIte] <;> omega
  have data (y) (hy : y ∈ U) : f y ∈ Icc 1 (min b ((k-1)/2)) ∧
      baseFee n k t r p x y = cost k t (f y) a (b-f y) p := by
    have he := hs y hy
    have hm := ext y hy
    have hw := (mem_filter.mp (hU hy)).2
    change 2*f y < k at hw
    have hl : f y ≠ 0 := by
      intro h
      rw [h,zero_mul] at hm
      split at he <;> omega
    have hb' := mem_board.mp (mem_stripe.mp (mem_erase.mp
      (local_sub _ _ _ _ (hU hy))).2).1
    by_cases hv : v=0
    · simp only [hv,ite_true] at he ha hb
      have hd : ((n:ℤ)-x).toNat = ((n:ℤ)-y).toNat + f y*r := by omega
      have hp : b = right n r y+f y := by
        rw [hb,right,right,hd,Nat.add_mul_div_right _ _ hr]
      refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rw [baseFee,min_eq_left he.le,max_eq_right he.le,ha,hp,Nat.add_sub_cancel]
    · simp only [hv,↓reduceIte] at he ha hb
      have hd : (x-1).toNat = (y-1).toNat + f y*r := by omega
      have hp : b = left r y+f y := by
        rw [hb,left,left,hd,Nat.add_mul_div_right _ _ hr]
      refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rw [baseFee,min_eq_right he.le,max_eq_left he.le,ha,hp,Nat.add_sub_cancel]
      unfold cost
      rw [add_comm (min t (left r y))]
  let w := fun i => cost k t i a (b-i) p
  have hsub : U.image f ⊆ Icc 1 (min b ((k-1)/2)) := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact (data y hy).1
  apply le_trans _ (sum_le_sum_of_subset (f:=w) hsub)
  rw [sum_image inj]
  exact le_of_eq (sum_congr rfl fun y hy => (data y hy).2)

end PairRay.Cliff

end
end Conjectures.Erdos272
