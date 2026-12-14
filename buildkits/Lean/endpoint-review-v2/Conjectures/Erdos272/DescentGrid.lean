module

public import Conjectures.Erdos272.DescentSlots

/-! Summing the available extensions through one point saves two ends on each grid. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Descent
open scoped Classical
open CloseRows

variable {n r : ℕ} {F : Family} {S : Block} {x y z : ℤ}

def partners (n r : ℕ) (x : ℤ) : Block := (stripe n r x).erase x

theorem card_partners (hx : x ∈ board n) (hr : 0 < r) :
    (partners n r x).card ≤ (n-1)/r := by
  have hx' : x ∈ stripe n r x := mem_stripe.mpr ⟨hx,by simp⟩
  have hl : Line (stripe n r x) r := by
    refine ⟨hr,⟨x,hx'⟩,fun hu hv => stripe_grid n r x hu hv,?_⟩
    intro u v w hu hv h₁ h₂ hd
    obtain ⟨hu,hu'⟩ := mem_stripe.mp hu
    have := mem_board.mp hu
    have := mem_board.mp (mem_stripe.mp hv).1
    exact mem_stripe.mpr ⟨mem_board.mpr (by omega),across hu' hd⟩
  have := hl.bounds (filter_subset ..)
  rw [partners,card_erase_of_mem hx']
  exact (Nat.le_div_iff_mul_le hr).mpr (by omega)

theorem two_ends (hx : x ∈ board n) (hr : 0 < r) (hy : y ∈ partners n r x) :
    amount n r x y ≤
      (if lo (partners n r x) < y then 1 else 0) +
      (if y < hi (partners n r x) then 1 else 0) := by
  obtain ⟨_,hy⟩ := mem_erase.mp hy
  obtain ⟨hy,hd⟩ := mem_stripe.mp hy
  have hx' := mem_board.mp hx
  have hy' := mem_board.mp hy
  have hs (z : ℤ) (hz : z ≠ x) (hz' : 1 ≤ z ∧ z ≤ n) (hd : (r:ℤ) ∣ z-x) :
      lo (partners n r x) ≤ z ∧ z ≤ hi (partners n r x) := by
    have hw : z ∈ partners n r x := mem_erase.mpr ⟨hz,mem_stripe.mpr ⟨mem_board.mpr hz',hd⟩⟩
    exact ⟨lo_le hw,le_hi hw⟩
  have hL (hl : 1+r ≤ min x y) : lo (partners n r x) < y := by
    have hz := hs (min x y-r) (by omega) (by omega) (by
      rcases le_total x y with he|he
      · simp [min_eq_left he]
      rw [min_eq_right he,sub_right_comm]
      exact dvd_sub hd (dvd_refl _))
    omega
  have hR (hu : max x y + r ≤ n) : y < hi (partners n r x) := by
    have hz := hs (max x y+r) (by omega) (by omega) (by
      rcases le_total x y with he|he
      · rw [max_eq_right he,add_sub_right_comm]
        exact dvd_add hd (dvd_refl _)
      simp [max_eq_left he])
    omega
  have hI (hm : r < (y-x).natAbs) :
      lo (partners n r x) < y ∨ y < hi (partners n r x) := by
    rcases le_total x y with he|he
    · have := hs (x+r) (by omega) (by omega) (by simp)
      omega
    have := hs (x-r) (by omega) (by omega) (by simp)
    omega
  unfold amount
  split_ifs <;> grind

theorem grid_fee (hx : x ∈ board n) (hr : 0 < r) :
    ∑ y ∈ partners n r x, amount n r x y ≤ 2*((n-1)/r-1) := by
  let Y := partners n r x
  have h := sum_le_sum (s:=Y) (fun y hy => two_ends hx hr hy)
  apply h.trans
  rw [sum_add_distrib,sum_boole,sum_boole]
  by_cases hu : Y.Nonempty
  · have hl : Y.filter (fun y => lo Y < y) ⊆ Y.erase (lo Y) := by
      intro y hy
      exact mem_erase.mpr ⟨(mem_filter.mp hy).2.ne',(mem_filter.mp hy).1⟩
    have hh : Y.filter (fun y => y < hi Y) ⊆ Y.erase (hi Y) := by
      intro y hy
      exact mem_erase.mpr ⟨(mem_filter.mp hy).2.ne,(mem_filter.mp hy).1⟩
    apply (Nat.add_le_add (card_le_card hl) (card_le_card hh)).trans
    rw [card_erase_of_mem (lo_mem hu),card_erase_of_mem (hi_mem hu),← two_mul]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (card_partners hx hr) 1)
  simp [not_nonempty_iff_eq_empty.mp hu]

def total (n : ℕ) := ∑ r ∈ Icc 1 n, r.primeFactors.card * (2*((n-1)/r-1))

theorem charge_line (hx : x ∈ board n) :
    ∑ y ∈ (board n).erase x, lineCost n x y ≤ total n := by
  have hi (y : ℤ) (hy : y ∈ (board n).erase x) :
      lineCost n x y ≤ ∑ r ∈ Icc 1 n, if y ∈ partners n r x then
        r.primeFactors.card*amount n r x y else 0 := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    rw [← sum_filter]
    apply sum_le_sum_of_subset
    intro r hr
    have hd := Nat.dvd_of_mem_divisors hr
    have hr0 := Nat.pos_of_mem_divisors hr
    have h1 := Nat.le_of_dvd (show 0 < (y-x).natAbs by omega) hd
    have := mem_board.mp hx
    have := mem_board.mp hy
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr0,by omega⟩,mem_erase.mpr
      ⟨hne,mem_stripe.mpr ⟨hy,Int.natCast_dvd.mpr hd⟩⟩⟩
  apply (sum_le_sum hi).trans
  rw [sum_comm]
  apply sum_le_sum
  intro r hr
  have hs : partners n r x ⊆ (board n).erase x := erase_subset_erase _ (filter_subset ..)
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,← mul_sum]
  exact Nat.mul_le_mul_left _ (grid_fee hx (mem_Icc.mp hr).1)

theorem star (hf : Good F) (hb : Inside n F) (hx : Star F x) (hx' : x ∈ board n) :
    ∑ S ∈ F, (exceptionalAt S x).card ≤ total n := by
  rw [incidence_eq F ((board n).erase x) (fun S => exceptionalAt S x)
    (fun S hS => (filter_subset ..).trans (erase_subset_erase _ (hb hS)))]
  apply le_trans _ (charge_line hx')
  apply sum_le_sum
  intro y hy
  apply le_trans _ (exceptional (hf.sub (through_sub F y)) (hb.sub (through_sub F y))
    (hx.sub (through_sub F y)) (star_through F y) (mem_erase.mp hy).1.symm)
  apply card_le_card
  intro S hS
  obtain ⟨hS,h₁⟩ := mem_filter.mp hS
  obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
  exact mem_filter.mpr ⟨mem_through.mpr ⟨hS,(mem_erase.mp h₂).2⟩,h₃⟩

end PairRay.Descent
end
end Conjectures.Erdos272
