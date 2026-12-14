module

public import Conjectures.Erdos272.Ramp23Balance
public import Conjectures.Erdos272.Rate23Pure

/-! A single combined price on all unblocked steps. -/

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Ramp23
open Finset
noncomputable section
open scoped Classical
open Plane Rate23

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d n t : ℕ}
variable {F : Family} {c : ℤ}

theorem capLower (hn : 300 ≤ n) (hd : 0 < d) (ht : d ≤ 10) : 376 ≤ Rate23.charge n d := by
  have hw : 24 ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hw 2) 2
  unfold Rate23.charge tariff pureFee
  split_ifs <;> omega


theorem valid_price : Eligible 23 2446 := by norm_num [Eligible,rate,rho]

theorem aligned (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hd : 0 < d) (ha : Aligned F c d) (hr : Right F c) (ht : Limited F c t)
    (hn : 300 ≤ n) (hu : n ≤ 574) (ht' : t ≤ 8) :
    ∃ (K : Pool) (A : Family), Slot n F c d K A ∧
      23*(byStep (regular F) d).card + 20*A.card ≤
        20*K.card + Rate23.charge n d + (if d ≤ t then 2070 else 0) := by
  obtain ⟨l,r,hg,hw⟩ := root_bounds hb hc d
  have cr := (roots_slice F c d).count
  have cv := ha.card_visitors
  have ct := visitors_roots F c d
  by_cases hv : (visitors F c d).Nonempty
  · obtain ⟨α,p,q,β,h⟩ := ha.window hf hr hv
    refine ⟨_,_,mixed_slot hf hb hc hd ha h l r,?_⟩
    have hdt := visitor_limited ht hv
    rw [card_image_of_injective _ (pair_inj c hd),ite_eq_left hdt,joint]
    have hfr : Frame _ _ _ _ _ _ _ _ := ⟨h,hg,ha.reach hf h⟩
    have h1 := (Nat.le_div_iff_mul_le hd).mpr hw.le
    have h2 : β ≤ ↑(n/d) := by
      have := h.pos
      have := h.lower
      have := h.middle
      have := h.upper
      have h3 : (β.toNat * d) ≤ n := by
        have hh : β = (β.toNat : ℤ) := by omega
        have hb' := ha.width hb hc h
        rw [hh] at hb'
        exact_mod_cast hb'.le
      have h4 := (Nat.le_div_iff_mul_le hd).mpr h3
      omega
    have hd' := Nat.div_le_self n d
    have hrate := Plane.extreme_payment hfr Plane.checked valid_price (by omega) (by omega) (by decide)
    have hb' := capLower hn hd (by omega)
    have htrap := trapped_le hf hd h c
    omega
  · refine ⟨_,_,pure_slot hf hb c hd l r,?_⟩
    have he := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hv)
    rw [card_image_of_injective _ (pair_inj c hd),card_empty]
    rcases hg with hg | ⟨hg,-⟩
    · have hrate := pay hg hu hd hw
      omega
    · rw [hg,card_empty] at cr
      omega


end
end Conjectures.Erdos272.ReserveGrid.Ramp23

