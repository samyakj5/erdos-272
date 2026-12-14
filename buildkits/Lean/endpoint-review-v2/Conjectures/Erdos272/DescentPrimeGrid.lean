module

public import Conjectures.Erdos272.DescentPrimeAssign

/-! Summing the two claims per direction under different rank limits. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.RankPrime
open scoped Classical
open PairRay.Descent (partners amount grid_fee)
open PairRay.Rank (localGrid local_sub local_index)
open CloseRows
variable {n k r p j : ℕ} {X : Block} {F : Family} {x y : ℤ}

def eligible (n k r p : ℕ) (x : ℤ) :=
  (localGrid n k r x).filter fun y => (y-x).natAbs/r + p ≤ k

theorem eligible_sub (n k r p : ℕ) (x : ℤ) :
    eligible n k r p x ⊆ localGrid n k r x := filter_subset ..

theorem card_gap (hr : 0 < r) (hX : X ⊆ localGrid n k r x)
    (hh : ∀ y ∈ X, (y-x).natAbs/r ≤ j) : X.card ≤ 2*j := by
  rw [two_mul,← marks_card]
  apply count_inj (idx x r)
  · intro y hy
    have he := local_index (hX hy)
    have hn := (mem_erase.mp (local_sub _ _ _ _ (hX hy))).1
    have h0 : idx x r y ≠ 0 := by
      intro h
      rw [h,pix_zero] at he
      exact hn he.symm
    have hp : (y-x).natAbs = r*(idx x r y).natAbs := by
      have hv : y-x = (r:ℤ)*idx x r y := by rw [← he,idx_pix hr,pix,add_sub_cancel_left]
      rw [hv,Int.natAbs_mul,Int.natAbs_natCast]
    have hs := hh y hy
    rw [hp,Nat.mul_div_cancel_left _ hr] at hs
    exact mem_marks.mpr (by omega)
  intro y hy z hz he
  exact (local_index (hX hy)).symm.trans ((congrArg (pix x r) he).trans (local_index (hX hz)))

def depth (k p : ℕ) := min ((k-1)/2) (k-p) + (k-1)/p
def cap (n k r p : ℕ) := 2*min ((n-1)/r-1) (depth k p)

theorem bounded (hx : x ∈ board n) (hr : 0 < r) (hp : 0 < p) :
    ∑ y ∈ eligible n k r p x, premium n k x y r p ≤ cap n k r p := by
  let X := eligible n k r p x
  have hX : X ⊆ localGrid n k r x := eligible_sub ..
  rw [cap,mul_min_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · have hu (y : ℤ) (_ : y ∈ X) : premium n k x y r p ≤ amount n r x y := by
      unfold premium
      split
      · exact le_rfl
      exact min_le_right ..
    exact (sum_le_sum hu).trans ((sum_le_sum_of_subset
      (hX.trans (local_sub ..))).trans (grid_fee hx hr))
  have hm (y : ℤ) (_ : y ∈ X) :
      premium n k x y r p ≤ 1 + if (y-x).natAbs/r*p < k then 1 else 0 := by
    unfold premium amount
    split_ifs <;> omega
  have ht := sum_le_sum hm
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole] at ht
  apply ht.trans
  rw [depth,mul_add]
  apply Nat.add_le_add
  · apply card_gap hr hX
    intro y hy
    have := (mem_filter.mp hy).2
    have := (mem_filter.mp (hX hy)).2
    omega
  apply card_gap hr ((filter_subset ..).trans hX)
  intro y hy
  rw [Nat.le_div_iff_mul_le hp]
  have := (mem_filter.mp hy).2
  omega

def total (n k : ℕ) := ∑ r ∈ Icc 1 n, ∑ p ∈ r.primeFactors, cap n k r p

theorem charge_line (hx : x ∈ board n) :
    ∑ y ∈ (board n).erase x, lineCost n k x y ≤ total n k := by
  have hi (y : ℤ) (hy : y ∈ (board n).erase x) :
      lineCost n k x y ≤ ∑ r ∈ Icc 1 n, ∑ p ∈ r.primeFactors, if y ∈ eligible n k r p x then
        premium n k x y r p else 0 := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    have hsub : Rank.orders k x y ⊆ Icc 1 n := by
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
    rw [← sum_filter]
    apply sum_le_sum_of_subset
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr
      ⟨hne,mem_stripe.mpr ⟨hy,Int.natCast_dvd.mpr hd⟩⟩,hk⟩,he⟩⟩
  apply (sum_le_sum hi).trans
  rw [sum_comm]
  apply sum_le_sum
  intro r hr
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  have hs : eligible n k r p x ⊆ (board n).erase x :=
    (eligible_sub ..).trans ((local_sub ..).trans (erase_subset_erase _ (filter_subset ..)))
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  exact bounded hx (mem_Icc.mp hr).1 (Nat.prime_of_mem_primeFactors hp).pos

theorem star (hf : Good F) (hb : Inside n F) (hx : Star F x) (hx' : x ∈ board n) :
    ∑ S ∈ F, (Rank.bad S x k).card ≤ total n k := by
  rw [incidence_eq F ((board n).erase x) (fun S => Rank.bad S x k)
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


end PairRay.RankPrime
end
end Conjectures.Erdos272
