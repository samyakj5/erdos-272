module

public import Conjectures.Erdos272.CliffAdaptive

/-! Keep one common root while estimating the side lengths of all grids. -/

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

variable {K : ℕ}
open Rank (localGrid local_sub)
open CloseRows (mem_stripe)
def glint (k t p a b : ℕ) := side k t p a b + side k t p b a

theorem glint_bound (hk : k ≤ K) (ha : a ≤ m) (hb : b ≤ j) :
    panel k t p a b + panel k t p b a ≤ glint K t p m j := by
  simp only [glint,side,panel,subtotal_eq]
  exact Nat.add_le_add (panel_mono hk ha hb) (panel_mono hk hb ha)

def box (n a b : ℕ) (x : ℤ) : Prop :=
  ((x-1).toNat ≤ a ∧ ((n:ℤ)-x).toNat ≤ b) ∨
    ((x-1).toNat ≤ b ∧ ((n:ℤ)-x).toNat ≤ a)

theorem slit (hc : box n a b x) (hk : k ≤ K) (hr : 0 < r) (p t : ℕ) :
    (∑ y ∈ localGrid n k r x, baseFee n k t r p x y) ≤ glint K t p (a/r) (b/r) := by
  have hp : panel k t p (left r x) (right n r x) + panel k t p (right n r x) (left r x) ≤
      glint K t p (a/r) (b/r) := by
    rcases hc with h|h
    · exact glint_bound hk (Nat.div_le_div_right h.1) (Nat.div_le_div_right h.2)
    rw [add_comm]
    exact glint_bound hk (Nat.div_le_div_right h.2) (Nat.div_le_div_right h.1)
  apply le_trans _ hp
  let T := localGrid n k r x
  rw [← sum_filter_add_sum_filter_not T (fun y => x < y)]
  apply Nat.add_le_add
  · exact orientation (v:=0) hr (filter_subset ..) (fun _ hy => (mem_filter.mp hy).2) rfl rfl t p
  · refine orientation (v:=1) hr (filter_subset ..) ?_ rfl rfl t p
    intro y hy
    obtain ⟨hy,hv⟩ := mem_filter.mp hy
    have he := (mem_erase.mp (local_sub _ _ _ _ hy)).1
    exact lt_of_le_of_ne (le_of_not_gt hv) he

def grid (M K t a b : ℕ) :=
  ∑ r ∈ Icc 1 M, ∑ p ∈ r.primeFactors, glint K t p (a/r) (b/r)

theorem wire (hc : box n a b x) (hx : x ∈ board n) (hn : n ≤ M) (hk : k ≤ K) (t : ℕ) :
    (∑ y ∈ (board n).erase x, fee n k t x y) ≤ grid M K t a b := by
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
  exact slit hc hk (mem_Icc.mp hr).1 p t

theorem bounded_star (hc : box n a b x) (hf : Good G) (hb : Inside n G) (hx : Star G x) (hx' : x ∈ board n)
    (hn : n ≤ M) (hk : k ≤ K) (t : ℕ) :
    (∑ S ∈ G, bill S x k t) ≤ grid M K t a b := by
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
  apply le_trans _ (wire hc hx' hn hk t)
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
