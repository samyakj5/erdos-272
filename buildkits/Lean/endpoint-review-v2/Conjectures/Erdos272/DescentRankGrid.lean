module

public import Conjectures.Erdos272.DescentRankAssign

/-! At most two occurrences of each early order on a grid. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Rank
open scoped Classical
open PairRay.Descent (partners amount grid_fee)
open CloseRows
variable {n k r : ℕ} {S : Block} {F : Family} {x y : ℤ}

def localGrid (n k r : ℕ) (x : ℤ) :=
  (partners n r x).filter fun y => 2*((y-x).natAbs/r) < k

theorem local_sub (n k r : ℕ) (x : ℤ) : localGrid n k r x ⊆ partners n r x := filter_subset ..

theorem local_index (hy : y ∈ localGrid n k r x) : pix x r (idx x r y) = y :=
  pix_idx (mem_stripe.mp (mem_erase.mp (local_sub _ _ _ _ hy)).2).2

theorem local_size (hr : 0 < r) : (localGrid n k r x).card ≤ 2*((k-1)/2) := by
  rw [two_mul,← marks_card]
  apply count_inj (idx x r)
  · intro y hy
    have he := local_index hy
    have hn := (mem_erase.mp (local_sub _ _ _ _ hy)).1
    have h0 : idx x r y ≠ 0 := by
      intro h
      rw [h,pix_zero] at he
      exact hn he.symm
    have hp : (y-x).natAbs = r*(idx x r y).natAbs := by
      have hv : y-x = (r:ℤ)*idx x r y := by rw [← he,idx_pix hr,pix,add_sub_cancel_left]
      rw [hv,Int.natAbs_mul,Int.natAbs_natCast]
    have hs := (mem_filter.mp hy).2
    rw [hp,Nat.mul_div_cancel_left _ hr] at hs
    exact mem_marks.mpr (by omega)
  intro y hy z hz he
  exact (local_index hy).symm.trans ((congrArg (pix x r) he).trans (local_index hz))

def cap (n k r : ℕ) := 2*min ((n-1)/r-1) (2*((k-1)/2))

theorem local_fee (hx : x ∈ board n) (hr : 0 < r) :
    ∑ y ∈ localGrid n k r x, amount n r x y ≤ cap n k r := by
  rw [cap,mul_min_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · exact (sum_le_sum_of_subset (local_sub n k r x)).trans (grid_fee hx hr)
  have h := sum_le_sum (s:=localGrid n k r x)
    (fun y _ => show amount n r x y ≤ 2 by unfold amount; split_ifs <;> omega)
  rw [sum_const,smul_eq_mul,mul_comm] at h
  exact h.trans (Nat.mul_le_mul_left _ (local_size hr))

def total (n k : ℕ) := ∑ r ∈ Icc 1 n, r.primeFactors.card * cap n k r

theorem charge_line (hx : x ∈ board n) :
    ∑ y ∈ (board n).erase x, lineCost n k x y ≤ total n k := by
  have hi (y : ℤ) (hy : y ∈ (board n).erase x) :
      lineCost n k x y ≤ ∑ r ∈ Icc 1 n, if y ∈ localGrid n k r x then
        r.primeFactors.card*amount n r x y else 0 := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    rw [← sum_filter]
    apply sum_le_sum_of_subset
    intro r hr
    obtain ⟨hr,hk⟩ := mem_filter.mp hr
    have hd := Nat.dvd_of_mem_divisors hr
    have hr0 := Nat.pos_of_mem_divisors hr
    have h1 := Nat.le_of_dvd (show 0 < (y-x).natAbs by omega) hd
    have := mem_board.mp hx
    have := mem_board.mp hy
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr0,by omega⟩,mem_filter.mpr ⟨mem_erase.mpr
      ⟨hne,mem_stripe.mpr ⟨hy,Int.natCast_dvd.mpr hd⟩⟩,hk⟩⟩
  apply (sum_le_sum hi).trans
  rw [sum_comm]
  apply sum_le_sum
  intro r hr
  have hs : localGrid n k r x ⊆ (board n).erase x :=
    (local_sub ..).trans (erase_subset_erase _ (filter_subset ..))
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,← mul_sum]
  exact Nat.mul_le_mul_left _ (local_fee hx (mem_Icc.mp hr).1)

theorem star (hf : Good F) (hb : Inside n F) (hx : Star F x) (hx' : x ∈ board n) :
    ∑ S ∈ F, (bad S x k).card ≤ total n k := by
  rw [incidence_eq F ((board n).erase x) (fun S => bad S x k)
    (fun S hS => (filter_subset ..).trans ((filter_subset ..).trans (erase_subset_erase _ (hb hS))))]
  apply le_trans _ (charge_line hx')
  apply sum_le_sum
  intro y hy
  apply le_trans _ (exceptional (hf.sub (through_sub F y)) (hb.sub (through_sub F y))
    (hx.sub (through_sub F y)) (star_through F y) (mem_erase.mp hy).1.symm)
  apply card_le_card
  intro S hS
  obtain ⟨hS,h₁⟩ := mem_filter.mp hS
  obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
  obtain ⟨h₄,h₅⟩ := mem_filter.mp h₂
  exact mem_filter.mpr ⟨mem_through.mpr ⟨hS,(mem_erase.mp h₄).2⟩,h₃,h₅⟩

end PairRay.Rank
end
end Conjectures.Erdos272
