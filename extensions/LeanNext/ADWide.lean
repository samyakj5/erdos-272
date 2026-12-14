module

public import LeanNext.ADLowerCharge
public import LeanNext.ADPure

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, equation
eq:pairs-two. Select the cheaper of the through reservation with
all visitors charged in full and the joint reservation at each step.
This is independent of the later choice of graph alternative. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADWide
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open scoped BigOperators Classical
noncomputable section

variable {n d h : ℕ} {F : Family} {W : Block} {c : ℤ} {B : Finset ℕ}

def price (n h d : ℕ) :=
  let cost := 115*StarEarly.fee n h d
  if d ≤ 6 then min (12200 - ADPure.rate ((n-1)/d)) cost else cost

def expense (n h : ℕ) :=
  (∑ d ∈ Icc 1 n, ADPure.rate ((n-1)/d)) + ∑ d ∈ Icc 1 18, price n h d

def Slot (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (d a : ℕ) : Prop :=
  ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
    115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
        100*(PairCells.assigned F c B d R).card ≤
      100*R.card + ADPure.rate ((n-1)/d) + a

theorem through_price (w : Witness F n c W) (hu : n ≤ 299) (B : Finset ℕ)
    (hd : 0 < d) {a : ℕ} (cover : d ∈ StarEarly.active F c → 115*countAt F c d ≤ a) :
    Slot F n c B d a := by
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have hs := pure_slot w.good w.inside c hd l r
  have span : l+r ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hi : (n-1)/d ≤ 298 := (Nat.div_le_self _ _).trans (by omega)
  have hp := ADPure.pure_grid hg span hi
  refine ⟨_,hs.board,hs.label,?_⟩
  have he := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [he,card_empty,card_image_of_injective _ (pair_inj c hd),← (roots_slice F c d).count]
  split
  next h => have := cover h; omega
  omega

theorem slot (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (B : Finset ℕ) (hd : 0 < d) (fee : countAt F c d ≤ StarEarly.fee n W.card d) :
    Slot F n c B d (if d ∈ StarEarly.active F c then price n W.card d else 0) := by
  by_cases he : d ∈ StarEarly.active F c
  · have h6 := (mem_Icc.mp (mem_filter.mp he).1).2
    rw [ite_eq_left he,price,ite_eq_left h6]
    rcases le_total (12200-ADPure.rate ((n-1)/d)) (115*StarEarly.fee n W.card d) with h|h
    · rw [min_eq_left h]
      obtain ⟨R,hR,label,hp⟩ :=
        ADLowerCharge.mixed_price w hr hu B (fun _ => 0) he
      rw [ite_eq_left he,ite_eq_left he] at hp
      dsimp only at hp
      refine ⟨R,hR,label,?_⟩
      rw [ite_eq_left he]
      omega
    rw [min_eq_right h]
    exact through_price w hu B hd (fun _ => Nat.mul_le_mul_left _ fee)
  exact through_price w hu B hd (fun h => (he h).elim)

def Visits (F : Family) (n : ℕ) (c : ℤ) (h : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → countAt F c d ≤ StarEarly.fee n h d ∧ (0 < countAt F c d → d ≤ 18)

theorem tails (hn : 100 ≤ n) (vis : Visits F n c h) :
    115*(∑ d ∈ Icc 1 n, countAt F c d) + (∑ d ∈ StarEarly.active F c, price n h d) ≤
      115*early F c + ∑ d ∈ Icc 1 18, price n h d := by
  have he : (∑ d ∈ Icc 1 18, countAt F c d) =
      ∑ d ∈ Icc 1 n, countAt F c d := by
    apply sum_subset
    · intro i hi
      rw [mem_Icc] at hi ⊢
      omega
    intro i hi hh
    have pos := (mem_Icc.mp hi).1
    by_contra h
    exact hh (mem_Icc.mpr ⟨pos,(vis i pos).2 (Nat.pos_of_ne_zero h)⟩)
  have hshort : (Icc 1 18).filter (fun i : ℕ => i ≤ 6) = Icc 1 6 := by
    ext i
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  have hs : (∑ i ∈ StarEarly.active F c, price n h i) ≤ ∑ i ∈ Icc 1 6, price n h i :=
    sum_le_sum_of_subset (filter_subset ..)
  have ht : 115*(∑ i ∈ (Icc 1 18).filter (fun i => ¬ i ≤ 6), countAt F c i) ≤
      ∑ i ∈ (Icc 1 18).filter (fun i => ¬ i ≤ 6), price n h i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [price,ite_eq_right (mem_filter.mp hi).2]
    exact Nat.mul_le_mul_left 115 (vis i (mem_Icc.mp (mem_filter.mp hi).1).1).1
  rw [← he,← sum_filter_add_sum_filter_not (Icc 1 18) (fun i => i ≤ 6) (countAt F c),
    ← sum_filter_add_sum_filter_not (Icc 1 18) (fun i => i ≤ 6) (price n h),
    hshort,StarNegative.early]
  omega

set_option maxHeartbeats 800000 in
theorem charge (w : Witness F n c W) (hr : Right F c)
    (hn : 100 ≤ n) (hu : n ≤ 299) (ho : Witnessed F c B) (hq : quota n c B = 0)
    (reserve : 115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card)
    (vis : Visits F n c W.card) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n W.card := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
          100*(PairCells.assigned F c B d R).card ≤
        100*R.card + ADPure.rate ((n-1)/d) +
          (if d ∈ StarEarly.active F c then price n W.card d else 0) := by
    by_cases hd : d ∈ live n B
    · have pos := (mem_Icc.mp (mem_filter.mp hd).1).1
      obtain ⟨R,hR⟩ := slot w hr hu B pos (vis d pos).1
      exact ⟨R,fun _ => hR⟩
    exact ⟨∅,fun h => (hd h).elim⟩
  choose K h using one
  have hk : Legal n c B K :=
    ⟨fun d hd => (h d hd).1,fun d hd => (h d hd).2.1⟩
  have hs := StarEarly.active_live w hn ho
  have hv := sum_le_sum (s := live n B) fun d hd => (h d hd).2.2
  simp only [sum_add_distrib,← mul_sum] at hv
  rw [ADLowCharge.selected_sum hs (countAt F c),ADLowCharge.selected_sum hs (price n W.card)] at hv
  have he : (∑ d ∈ live n B, (roots F c d).card) =
      ∑ d ∈ Icc 1 n, (roots F c d).card := by
    apply sum_subset (filter_subset ..)
    intro d hd hnot
    have hblock : Blocked B d := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨hd,h⟩)
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨S,hS⟩
    obtain ⟨ht,hc⟩ := mem_through.mp hS
    exact (PairBlockers.blocked_row w.good ho hblock ht).2 hc
  rw [he] at hv
  have hfee : (∑ d ∈ live n B, ADPure.rate ((n-1)/d)) ≤
      ∑ d ∈ Icc 1 n, ADPure.rate ((n-1)/d) := sum_le_sum_of_subset (filter_subset ..)
  have hg := global_count w.good w.inside w.point ho hk
  rw [hq,source] at hg
  have steps := steps_count w.inside
  simp_rw [← visitors_roots F c,sum_add_distrib] at steps
  have tail := tails hn vis
  have split := StarEarly.split_early F c
  unfold countAt at hv tail split reserve
  unfold expense
  omega

end
end Conjectures.Erdos272.Middle.ADWide
