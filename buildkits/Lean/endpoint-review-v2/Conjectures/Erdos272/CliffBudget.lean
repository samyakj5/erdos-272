module

public import Conjectures.Erdos272.CliffPanel

/-! Take the most expensive split of each grid between the two sides of a root. -/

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

variable {K A H : ℕ}
open Rank (localGrid local_sub)
open CloseRows (mem_stripe)
def rack (k t p m : ℕ) :=
  (Icc 0 m).sup (fun i => panel k t p i (m-i) + panel k t p (m-i) i)

theorem flag_mono (h : k ≤ K) (he : holeFlag k i p) : holeFlag K i p := by
  obtain ⟨q,hq,hp,hd,hu⟩ := he
  exact ⟨q,hq,hp,hd,hu.trans_le h⟩

theorem cost_mono (hk : k ≤ K) (ha : a ≤ A) (hb : b ≤ H) :
    cost k t i a b p ≤ cost K t i A H p := by
  unfold cost
  have hh := flag_mono (p:=p) (i:=i) hk
  apply max_le_max
  · by_cases h : holeFlag k i p
    · rw [ite_eq_left h,ite_eq_left (hh h)]
    rw [ite_eq_right h]
    exact Nat.zero_le _
  by_cases h : i*p < k
  · rw [ite_eq_left h,ite_eq_left (h.trans_le hk)]
    exact Nat.add_le_add (min_le_min (le_refl _) ha) (min_le_min (le_refl _) hb)
  rw [ite_eq_right h]
  exact Nat.zero_le _

theorem panel_mono (hk : k ≤ K) (ha : a ≤ A) (hb : b ≤ H) :
    panel k t p a b ≤ panel K t p A H := by
  have hsub : Icc 1 (min b ((k-1)/2)) ⊆ Icc 1 (min H ((K-1)/2)) :=
    Icc_subset_Icc (le_refl _) (by omega)
  apply le_trans _ (sum_le_sum_of_subset hsub)
  exact sum_le_sum (fun _ _ => cost_mono hk ha (Nat.sub_le_sub_right hb _))

theorem panel_le (hk : k ≤ K) (h : a+b ≤ m) :
    panel k t p a b + panel k t p b a ≤ rack K t p m := by
  have h₁ := panel_mono (t:=t) (p:=p) hk (le_refl a) (show b ≤ m-a by omega)
  have h₂ := panel_mono (t:=t) (p:=p) hk (show b ≤ m-a by omega) (le_refl a)
  exact (Nat.add_le_add h₁ h₂).trans (Finset.le_sup (s:=Icc 0 m) (f:=fun i =>
    panel K t p i (m-i) + panel K t p (m-i) i) (mem_Icc.mpr ⟨Nat.zero_le a,by omega⟩))

theorem array (hx : x ∈ board n) (hn : n ≤ M) (hk : k ≤ K) (hr : 0 < r) (p t : ℕ) :
    (∑ y ∈ localGrid n k r x, baseFee n k t r p x y) ≤ rack K t p ((M-1)/r) := by
  have hm := mem_board.mp hx
  have hb : left r x + right n r x ≤ (M-1)/r := by
    rw [left,right,Nat.le_div_iff_mul_le hr,add_mul]
    have ha := Nat.div_mul_le_self (x-1).toNat r
    have hb := Nat.div_mul_le_self ((n:ℤ)-x).toNat r
    omega
  apply le_trans _ (panel_le hk hb)
  let T := localGrid n k r x
  rw [← sum_filter_add_sum_filter_not T (fun y => x < y)]
  apply Nat.add_le_add
  · exact orientation (v:=0) hr (filter_subset ..) (fun _ hy => (mem_filter.mp hy).2) rfl rfl t p
  · refine orientation (v:=1) hr (filter_subset ..) ?_ rfl rfl t p
    intro y hy
    obtain ⟨hy,hv⟩ := mem_filter.mp hy
    have he := (mem_erase.mp (local_sub _ _ _ _ hy)).1
    exact lt_of_le_of_ne (le_of_not_gt hv) he

def reserve (M K t : ℕ) :=
  ∑ r ∈ Icc 1 M, ∑ p ∈ r.primeFactors, rack K t p ((M-1)/r)

theorem line (hx : x ∈ board n) (hn : n ≤ M) (hk : k ≤ K) (t : ℕ) :
    (∑ y ∈ (board n).erase x, fee n k t x y) ≤ reserve M K t := by
  have hi (y : ℤ) (hy : y ∈ (board n).erase x) :
      fee n k t x y ≤ ∑ r ∈ Icc 1 M, ∑ p ∈ r.primeFactors, if y ∈ localGrid n k r x then
        baseFee n k t r p x y else 0 := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    have hsub : Rank.orders k x y ⊆ Icc 1 M := by
      intro r hr
      obtain ⟨hr,-⟩ := mem_filter.mp hr
      have hr0 := Nat.pos_of_mem_divisors hr
      have h1 := Nat.le_of_dvd (show 0 < (y-x).natAbs by omega) (Nat.dvd_of_mem_divisors hr)
      have := mem_board.mp hx
      have := mem_board.mp hy
      exact mem_Icc.mpr ⟨hr0,by omega⟩
    apply le_trans _ (sum_le_sum_of_subset hsub)
    apply sum_le_sum
    intro r hr
    obtain ⟨hr,hk⟩ := mem_filter.mp hr
    have hd := Nat.dvd_of_mem_divisors hr
    have ht : y ∈ localGrid n k r x := mem_filter.mpr ⟨mem_erase.mpr
      ⟨hne,mem_stripe.mpr ⟨hy,Int.natCast_dvd.mpr hd⟩⟩,hk⟩
    exact sum_le_sum (fun _ _ => le_of_eq (ite_eq_left ht).symm)
  apply (sum_le_sum hi).trans
  rw [sum_comm]
  apply sum_le_sum
  intro r hr
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  have hs : localGrid n k r x ⊆ (board n).erase x :=
    (local_sub ..).trans (erase_subset_erase _ (filter_subset ..))
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  exact array hx hn hk (mem_Icc.mp hr).1 p t

theorem star (hf : Good G) (hb : Inside n G) (hx : Star G x) (hx' : x ∈ board n)
    (hn : n ≤ M) (hk : k ≤ K) (t : ℕ) :
    (∑ S ∈ G, bill S x k t) ≤ reserve M K t := by
  have hsum : (∑ S ∈ G, bill S x k t) =
      ∑ y ∈ (board n).erase x, ∑ S ∈ G.filter (fun S => y ∈ early S x k), loss S x y t := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro S hS
    have hd : early S x k ⊆ (board n).erase x :=
      (filter_subset ..).trans (erase_subset_erase _ (hb hS))
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hd]
    rfl
  rw [hsum]
  apply le_trans _ (line hx' hn hk t)
  apply sum_le_sum
  intro y hy
  let A := G.filter fun S => y ∈ early S x k
  have hs : A ⊆ G := filter_subset ..
  exact fee_bound (hf.sub hs) (hb.sub hs) (mem_erase.mp hy).1.symm (hx.sub hs)
    (fun _ h => (mem_erase.mp (mem_filter.mp (mem_filter.mp h).2).1).2)
    (fun _ h => (mem_filter.mp (mem_filter.mp h).2).2)

end PairRay.Cliff

end
end Conjectures.Erdos272
