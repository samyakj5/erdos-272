module

public import LeanNext.ADLowCharge

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, equation
eq:pairs-two at u=115 and z=100. This version takes an arbitrary
certified through rate and records an absolute bound at each
occupied mixed step. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerCharge
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open scoped BigOperators Classical
noncomputable section

variable {n d : ℕ} {F : Family} {W : Block} {c : ℤ} {B : Finset ℕ} {rate : ℕ → ℕ}

theorem eligible : Plane.Eligible 23 2440 := by
  norm_num [Plane.Eligible, Plane.rate, Plane.rho]

def Through (rate : ℕ → ℕ) : Prop :=
  ∀ {V : Pool} {l r w : ℕ}, (Grid V l r ∨ (V = ∅ ∧ l = 0 ∧ r = 0)) →
    l+r ≤ w → w ≤ 298 → 115*V.card ≤ 100*(bills V l r).card + rate w

def Slot (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (rate : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
    115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
        100*(PairCells.assigned F c B d R).card ≤
      100*R.card + rate ((n-1)/d) + (if d ∈ StarEarly.active F c then 12200 else 0)

theorem through_price (w : Witness F n c W) (hu : n ≤ 299)
    (cost : Through rate) (B : Finset ℕ) (hd : 0 < d) (off : d ∉ StarEarly.active F c) :
    Slot F n c B rate d := by
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have hs := pure_slot w.good w.inside c hd l r
  have span : l+r ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hi : (n-1)/d ≤ 298 := (Nat.div_le_self _ _).trans (by omega)
  have hp := cost hg span hi
  refine ⟨_,hs.board,hs.label,?_⟩
  have he := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [ite_eq_right off,ite_eq_right off,he,card_empty,
    card_image_of_injective _ (pair_inj c hd),← (roots_slice F c d).count]
  omega

theorem mixed_price (w : Witness F n c W) (hr : Right F c)
    (hu : n ≤ 299) (B : Finset ℕ) (rate : ℕ → ℕ) (he : d ∈ StarEarly.active F c) :
    Slot F n c B rate d := by
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp he
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,h⟩ := ha.window w.good hr (card_pos.mp hv)
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have frame : ReserveGrid.Frame (cells (roots F c d) c d)
      (cells (visitors F c d) c d) α p q β l r :=
    ⟨h,hg,ha.reach w.good h⟩
  have h1 : l+r ≤ 574 := by
    have := Nat.mul_le_mul_left (l+r) hd1
    omega
  have h2 : β ≤ (574:ℕ) := by
    have := ha.width w.inside w.point h
    have hpos := h.pos.le.trans (h.lower.trans (h.middle.trans h.upper))
    have hmul := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ d by omega) hpos
    rw [mul_one] at hmul
    omega
  have hs := mixed_slot w.good w.inside w.point hd1 ha h l r
  have ht := (card_le_card (PairCells.assigned_sub (B := B) hs)).trans
    (trapped_le w.good hd1 h c)
  have pay := Plane.extreme_payment frame Plane.checked eligible h1 h2 (by decide)
  rw [(roots_slice F c d).count,ha.card_visitors] at pay
  have hp : 23*((roots F c d).card+(visitors F c d).card) +
      20*(spare (cells (visitors F c d) c d) α p q β).card ≤
      20*(joint F c d α p q β l r).card + 2440 := pay
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left he,ite_eq_left he,card_image_of_injective _ (pair_inj c hd1),countAt]
  omega

set_option maxHeartbeats 800000 in
theorem selected (w : Witness F n c W) (hr : Right F c)
    (hl : 100 ≤ n) (hu : n ≤ 299) (ho : Witnessed F c B) (hq : quota n c B = 0)
    (cost : Through rate) :
    100*(source F c).card + 115*(regular F).card + 100*(blockPool n c B).card +
        115*(∑ i ∈ StarEarly.active F c, countAt F c i) ≤
      100*(n-1).choose 2 + (∑ i ∈ Icc 1 n, rate ((n-1)/i)) +
        115*(∑ i ∈ Icc 1 n, countAt F c i) + 12200*(StarEarly.active F c).card := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
          100*(PairCells.assigned F c B d R).card ≤
        100*R.card + rate ((n-1)/d) + (if d ∈ StarEarly.active F c then 12200 else 0) := by
    by_cases hd : d ∈ live n B
    · have slot : Slot F n c B rate d := by
        by_cases ha : d ∈ StarEarly.active F c
        · exact mixed_price w hr hu B rate ha
        exact through_price w hu cost B (mem_Icc.mp (mem_filter.mp hd).1).1 ha
      obtain ⟨R,hR⟩ := slot
      exact ⟨R,fun _ => hR⟩
    exact ⟨∅,fun h => (hd h).elim⟩
  choose K h using one
  have hk : Legal n c B K :=
    ⟨fun d hd => (h d hd).1,fun d hd => (h d hd).2.1⟩
  have hs := StarEarly.active_live w hl ho
  have hv := sum_le_sum (s := live n B) fun d hd => (h d hd).2.2
  simp only [sum_add_distrib,← mul_sum] at hv
  rw [ADLowCharge.selected_sum hs (countAt F c),ADLowCharge.selected_sum hs (fun _ => 12200),
    sum_const,smul_eq_mul,mul_comm _ 12200] at hv
  have he : (∑ d ∈ live n B, (roots F c d).card) =
      ∑ d ∈ Icc 1 n, (roots F c d).card := by
    apply sum_subset (filter_subset ..)
    intro d hd hn
    have hblock : Blocked B d := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hd,h⟩)
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨S,hS⟩
    obtain ⟨ht,hc⟩ := mem_through.mp hS
    exact (PairBlockers.blocked_row w.good ho hblock ht).2 hc
  rw [he] at hv
  have hfee : (∑ d ∈ live n B, rate ((n-1)/d)) ≤
      ∑ d ∈ Icc 1 n, rate ((n-1)/d) := sum_le_sum_of_subset (filter_subset ..)
  have hg := global_count w.good w.inside w.point ho hk
  rw [hq] at hg
  have steps := steps_count w.inside
  simp_rw [← visitors_roots F c,sum_add_distrib] at steps
  unfold countAt at hv ⊢
  omega

end
end Conjectures.Erdos272.Middle.ADLowerCharge
