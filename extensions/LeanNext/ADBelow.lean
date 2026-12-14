module

public import LeanNext.ADFifth
public import LeanNext.ADSharpHigh

/-!
Proposition prop:pairs-long, paper/tex/pairs.tex, graph alternatives
of eq:pairs-two on boards 150 through 159. At each of the first six
steps choose between a pure rectangle and two prices for an occupied
aligned grid. Charge only actual occupied aligned steps. For the first
two heights the absence of such a step at five is material. ADFifth
handles its presence by a separate short-progression count.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADBelow
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n d h : ℕ} {F : Family} {W Y : Block} {c u : ℤ} {B : Finset ℕ}

def price (n h d : ℕ) : ℕ :=
  let raw := 115*StarEarly.fee n h d
  if d ≤ 6 then
    if d = 5 ∧ h ≤ 11 then 0 else
    min (min 12200 (8325+5*StarEarly.fee n 3 d) - ADPure.rate ((n-1)/d)) raw
  else raw

def expense (n h : ℕ) : ℕ :=
  (∑ d ∈ Icc 1 n, ADPure.rate ((n-1)/d)) + ∑ d ∈ Icc 1 n, price n h d

private theorem interpolation (w : Witness F n c W) (hr : Right F c)
    (hn : 150 ≤ n) (hu : n ≤ 159) (B : Finset ℕ) (act : d ∈ StarEarly.active F c) :
    ADWide.Slot F n c B d (8325+5*StarEarly.fee n 3 d-ADPure.rate ((n-1)/d)) := by
  obtain ⟨hd,h6⟩ := mem_Icc.mp (mem_filter.mp act).1
  have eq : longProgressions F 3 d = byStep (regular F) d := by
    unfold longProgressions
    exact filter_true_of_mem (fun _ hi => (mem_regular.mp (mem_byStep.mp hi).1).2.2)
  have rows : (roots F c d).card + countAt F c d ≤ StarEarly.fee n 3 d := by
    have bound := step_capacity w (by decide : 2 ≤ 3) hd
    rw [eq] at bound
    rw [countAt,visitors_roots,StarEarly.fee]
    omega
  obtain ⟨R,sub,label,hp⟩ := ADLowCharge.mixed_price w hr (by omega) (by omega) B act
  rw [ite_eq_left act,ite_eq_left act,ADLowCharge.occupied_rate (n := n) (by omega) h6] at hp
  refine ⟨R,sub,label,?_⟩
  rw [ite_eq_left act]
  omega

theorem slot (w : Witness F n c W) (hr : Right F c) (hn : 150 ≤ n)
    (hu : n ≤ 159) (hm : 10 ≤ W.card) (off : W.card ≤ 11 → 5 ∉ StarEarly.active F c)
    (B : Finset ℕ) (hd : 0 < d) :
    ADWide.Slot F n c B d (if d ∈ StarEarly.active F c then price n W.card d else 0) := by
  by_cases act : d ∈ StarEarly.active F c
  case neg => exact ADWide.through_price w (by omega) B hd (fun h => (act h).elim)
  have h6 := (mem_Icc.mp (mem_filter.mp act).1).2
  have allowed : ¬(d = 5 ∧ W.card ≤ 11) := fun h => off h.2 (h.1 ▸ act)
  have fee := StarEarly.visit_fee w (by omega) hd
  rcases le_total 12200 (8325+5*StarEarly.fee n 3 d) with a|a
  · have same : price n W.card d = ADWide.price n W.card d := by
      simp only [price,ADWide.price,ite_eq_left h6,ite_eq_right allowed,min_eq_left a]
    rw [same]
    exact ADWide.slot w hr (by omega) B hd fee
  rw [ite_eq_left act]
  simp only [price,ite_eq_left h6,ite_eq_right allowed,min_eq_right a]
  rcases le_total (8325+5*StarEarly.fee n 3 d-ADPure.rate ((n-1)/d))
      (115*StarEarly.fee n W.card d) with b|b
  · rw [min_eq_left b]
    exact interpolation w hr hn hu B act
  rw [min_eq_right b]
  exact ADWide.through_price w (by omega) B hd (fun _ => Nat.mul_le_mul_left _ fee)

/-- Any schedule paying the full visitor fee past step six can be
summed without a cutoff on the nonzero steps. -/
private theorem tails {P : ℕ → ℕ} (hn : 100 ≤ n)
    (tail : ∀ i, 6 < i → 115*countAt F c i ≤ P i) :
    115*(∑ d ∈ Icc 1 n, countAt F c d) + (∑ d ∈ StarEarly.active F c, P d) ≤
      115*early F c + ∑ d ∈ Icc 1 n, P d := by
  have all (d : ℕ) (_hd : d ∈ Icc 1 n) :
      115*countAt F c d + (if d ∈ StarEarly.active F c then P d else 0) ≤
        115*(if d ≤ 6 then countAt F c d else 0) + P d := by
    by_cases h : d ≤ 6
    · rw [ite_eq_left h]
      split <;> omega
    have inactive : d ∉ StarEarly.active F c := fun ha => h (mem_Icc.mp (mem_filter.mp ha).1).2
    rw [ite_eq_right inactive,ite_eq_right h]
    have := tail d (by omega)
    omega
  have incl : StarEarly.active F c ⊆ Icc 1 n := by
    intro i hi
    have := mem_Icc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr (by omega)
  have six : (Icc 1 n).filter (fun i => i ≤ 6) = Icc 1 6 := by
    ext i
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  have sum := sum_le_sum all
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr incl,← sum_filter,six] at sum
  exact sum

set_option maxHeartbeats 800000 in
/-- Sum a through rate and any schedule of extra charges satisfying
the individual slots and the visitor condition. -/
theorem aggregate (w : Witness F n c W) (hn : 100 ≤ n) (P : ℕ → ℕ)
    (ho : Witnessed F c B) (hq : quota n c B = 0)
    (reserve : 115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card)
    (pick : ∀ d : ℕ, 0 < d →
      ADWide.Slot F n c B d (if d ∈ StarEarly.active F c then P d else 0))
    (tail : ∀ i, 6 < i → 115*countAt F c i ≤ P i) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + ((∑ i ∈ Icc 1 n, ADPure.rate ((n-1)/i)) + ∑ i ∈ Icc 1 n, P i) := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
          100*(PairCells.assigned F c B d R).card ≤
        100*R.card + ADPure.rate ((n-1)/d) + (if d ∈ StarEarly.active F c then P d else 0) := by
    by_cases hd : d ∈ live n B
    · obtain ⟨R,hR⟩ := pick d (mem_Icc.mp (mem_filter.mp hd).1).1
      exact ⟨R,fun _ => hR⟩
    exact ⟨∅,fun h => (hd h).elim⟩
  choose K h using one
  have hk : Legal n c B K := ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2.1⟩
  have sub := StarEarly.active_live w hn ho
  have sums := sum_le_sum (s := live n B) fun i hi => (h i hi).2.2
  simp only [sum_add_distrib,← mul_sum] at sums
  rw [ADLowCharge.selected_sum sub (countAt F c),ADLowCharge.selected_sum sub P] at sums
  have roots_eq : (∑ i ∈ live n B, (roots F c i).card) = ∑ i ∈ Icc 1 n, (roots F c i).card := by
    apply sum_subset (filter_subset ..)
    intro i hi absent
    have block : Blocked B i := by
      by_contra hbad
      exact absent (mem_filter.mpr ⟨hi,hbad⟩)
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨S,hS⟩
    obtain ⟨ht,hc⟩ := mem_through.mp hS
    exact (PairBlockers.blocked_row w.good ho block ht).2 hc
  rw [roots_eq] at sums
  have pure : (∑ i ∈ live n B, ADPure.rate ((n-1)/i)) ≤
      ∑ i ∈ Icc 1 n, ADPure.rate ((n-1)/i) := sum_le_sum_of_subset (filter_subset ..)
  have ledger := global_count w.good w.inside w.point ho hk
  rw [hq,source] at ledger
  have steps := steps_count w.inside
  simp_rw [← visitors_roots F c,sum_add_distrib] at steps
  have later := tails hn tail
  have split := StarEarly.split_early F c
  unfold countAt at sums later split reserve
  omega

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 150 ≤ n)
    (hu : n ≤ 159) (hm : 10 ≤ W.card) (off : W.card ≤ 11 → 5 ∉ StarEarly.active F c) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n W.card := by
  obtain ⟨B,ho,hq,reserve⟩ := ADSharpHigh.outside w hn hu (by omega)
  refine aggregate w (by omega) (price n W.card) ho hq reserve
    (fun _ hd => slot w hr hn hu hm off B hd) ?_
  intro i hi
  simp only [price,ite_eq_right (show ¬ i ≤ 6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

private def entry (n base h : ℕ) : Bool :=
  ADFinal.test n h (base + ADFinal.total (price n h) n) (n-4)

private def row (n : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADPure.rate ((n-1)/d)) n
  scan (fun j => entry n base (10+j)) 18

section
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
private theorem block1 : scan (fun j => row (150+j)) 5 = true := by decide +kernel
private theorem block2 : scan (fun j => row (155+j)) 5 = true := by decide +kernel
end

theorem paid (hn : 150 ≤ n) (hu : n ≤ 159) (hm : 10 ≤ h) (cap : h ≤ 27) :
    ADWideGraph.Checks n h (expense n h) := by
  have pass : row n = true := by
    by_cases low : n < 155
    · exact scan_block (f := row) (start := 150) (len := 5) block1 hn low
    exact scan_block (f := row) (start := 155) (len := 5) block2 (by omega) (by omega)
  have check := scan_block
    (f := entry n (ADFinal.total (fun d => ADPure.rate ((n-1)/d)) n))
    (start := 10) (len := 18) (i := h) pass hm (by omega)
  simp only [entry,ADFinal.total_eq] at check
  exact ADFinal.test_ok check

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 150 ≤ n) (hu : n ≤ 159)
    (hm : 10 ≤ W.card) (cap : W.card ≤ 27) : F.card ≤ szabo n := by
  by_cases special : W.card ≤ 11 ∧ 5 ∈ StarEarly.active F c
  · exact ADFifth.bound w hr r hk hn hu (by omega) special.1 special.2
  have paidAt := charge w hr hn hu hm (fun h a => special ⟨h,a⟩)
  exact ADWideGraph.bound w r hk (by omega) (by omega) (by omega)
    paidAt (paid hn hu hm cap)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 150 ≤ n) (hu : n ≤ 159)
    (hm : 10 ≤ W.card) (cap : W.card ≤ 27) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm cap
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm) (by simpa using cap)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADBelow
