module

public import LeanNext.ADMultiCharge
public import LeanNext.ADHeight

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
At height at least 28, a single obstruction pays all the unaligned
steps. If any aligned avoider remains, every rooted progression must
reach the positive side. Otherwise there is no mixed cost. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADRange
open Finset WorstPoint ReserveGrid CoverGraph StarNegative
open PairAggregate (Witnessed)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n d h : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem zones : ∀ i ∈ range 40, ∀ j ∈ Icc 2 6,
    23*(∑ d ∈ Icc j 6, StarEarly.fee (100+i) 28 d) ≤ 10*low (100+i) j := by
  decide +kernel

theorem visits (w : Witness F n c W) (hm : 28 ≤ W.card) (hd : 0 < d) :
    countAt F c d ≤ StarEarly.fee n 28 d := by
  have sub : visitors F c d ⊆ longProgressions F 28 d := by
    intro S hs
    obtain ⟨row,miss⟩ := mem_avoids.mp hs
    exact mem_filter.mpr ⟨row,hm.trans
      (w.lower S (mem_avoids.mpr ⟨step_sub Subset.rfl d row,miss⟩))⟩
  apply (card_le_card sub).trans
  unfold StarEarly.fee
  have := step_capacity w (show 2 ≤ 28 by decide) hd
  omega

theorem outside (w : Witness F n c W) (hn : 100 ≤ n) (hu : n ≤ 139)
    (hm : 28 ≤ W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card := by
  by_cases existsStep : (StarEarly.outside F c).Nonempty
  case neg =>
    refine ⟨∅,fun _ h => (notMem_empty _ h).elim,no_quota (d := 2) (empty_subset _) n c,?_⟩
    rw [not_nonempty_iff_eq_empty.mp existsStep,sum_empty,mul_zero]
    exact Nat.zero_le _
  obtain ⟨j,hj,least⟩ := exists_min_image (StarEarly.outside F c) id existsStep
  obtain ⟨two,six,block⟩ := StarEarly.outside_obstruction hj
  have sub : StarEarly.outside F c ⊆ Icc j 6 := fun i hi =>
    mem_Icc.mpr ⟨least i hi,(StarEarly.outside_obstruction hi).2.1⟩
  have pay : (∑ i ∈ StarEarly.outside F c, countAt F c i) ≤
      ∑ i ∈ Icc j 6, StarEarly.fee n 28 i :=
    (sum_le_sum (fun i hi => visits w hm
      (show 0 < i by have := (mem_Icc.mp (sub hi)).1; omega))).trans (sum_le_sum_of_subset sub)
  have ok := zones (n-100) (mem_range.mpr (by omega)) j (mem_Icc.mpr ⟨two,six⟩)
  rw [show 100+(n-100)=n by omega] at ok
  have zone := lower_zone w.point (show 0 < j by omega)
  have pool : (pairs (ReserveGrid.zone n c j)).card ≤ (blockPool n c {j}).card :=
    card_le_card (zone_pool (by simp))
  have one : ({j} : Finset ℕ) ⊆ {j,j+1} := singleton_subset_iff.mpr (by simp)
  refine ⟨{j},?_,no_quota one n c,by omega⟩
  intro i hi
  rwa [mem_singleton.mp hi]

theorem no_tail (w : Witness F n c W) (hu : n ≤ 139) (hm : 28 ≤ W.card) (hd : 6 < d) :
    countAt F c d = 0 := by
  by_contra h
  have := ADSharpHigh.visit_limit w (Nat.pos_of_ne_zero h)
  have top : PairBlockers.limit n W.card < 7 := by
    rw [PairBlockers.limit,Nat.div_lt_iff_lt_mul (by omega : 0 < W.card-1)]
    omega
  omega

def extra (n h d : ℕ) := if d ≤ 6 then
    min (12200-ADMultiGate.rate ((n-1)/d)) (115*StarEarly.fee n h d) else 0

theorem slot (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 139)
    (hm : 28 ≤ W.card) (active : (StarEarly.active F c).Nonempty)
    (B : Finset ℕ) (hd : 0 < d) :
    ADMultiCharge.Slot F n c B d (if d ∈ StarEarly.active F c then extra n W.card d else 0) := by
  by_cases he : d ∈ StarEarly.active F c
  case neg =>
    exact ADMultiCharge.through_price w hr (by omega) active B hd (fun h => (he h).elim)
  have h6 := (mem_Icc.mp (mem_filter.mp he).1).2
  rw [ite_eq_left he,extra,ite_eq_left h6]
  rcases le_total (12200-ADMultiGate.rate ((n-1)/d)) (115*StarEarly.fee n W.card d) with h|h
  · rw [min_eq_left h]
    exact ADMultiCharge.mixed_price w hr (by omega) B he
  rw [min_eq_right h]
  exact ADMultiCharge.through_price w hr (by omega) active B hd
    (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) hd))

def cutoff (n : ℕ) :=
  if 131 ≤ n then 28 else if 128 ≤ n then 32 else if 126 ≤ n then 33
  else if 123 ≤ n then 35 else if 119 ≤ n then 37 else if 116 ≤ n then 38
  else if 113 ≤ n then 39 else 43

def cost (n h : ℕ) :=
  max (∑ i ∈ Icc 1 n, ADPure.rate ((n-1)/i))
    (if cutoff n ≤ h then (∑ i ∈ Icc 1 n, ADMultiGate.rate ((n-1)/i)) +
      (∑ i ∈ Icc 1 6, extra n h i) else 0)

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n) (hu : n ≤ 139)
    (hm : 28 ≤ W.card) (large : (StarEarly.active F c).Nonempty → cutoff n ≤ W.card) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + cost n W.card := by
  obtain ⟨B,ho,hq,reserve⟩ := outside w hn hu hm
  by_cases act : (StarEarly.active F c).Nonempty
  · have bill := ADMultiCharge.aggregate w hn (extra n W.card) ho hq reserve
      (fun _ hd => slot w hr hu hm act B hd)
      (fun _ hd => by rw [no_tail w hu hm hd,mul_zero]; exact Nat.zero_le _)
    have eq : (∑ i ∈ Icc 1 6, extra n W.card i) = ∑ i ∈ Icc 1 n, extra n W.card i := by
      apply sum_subset
      · intro i hi
        rw [mem_Icc] at hi ⊢
        omega
      intro i hi hh
      have ne : ¬ i ≤ 6 := fun h => hh (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h⟩)
      exact ite_eq_right ne
    rw [← eq] at bill
    rw [cost,ite_eq_left (large act)]
    exact bill.trans (Nat.add_le_add_left (le_max_right _ _) _)
  have bill := ADBelow.aggregate w hn (fun _ => 0) ho hq reserve
    (fun d hd => ADWide.through_price w (by omega) B hd
      (fun h => (act ⟨d,h⟩).elim))
    (fun _ hd => by rw [no_tail w hu hm hd,mul_zero])
  simp only [sum_const_zero,Nat.add_zero] at bill
  exact bill.trans (Nat.add_le_add_left (le_max_left _ _) _)

private def entry (n plain direct h : ℕ) : Bool :=
  let E := max plain (if cutoff n ≤ h then direct+ADFinal.total (extra n h) 6 else 0)
  ADSharpHigh.test n h E (n-(h-(39-h)))

private def row (n : ℕ) : Bool :=
  let plain := ADFinal.total (fun i => ADPure.rate ((n-1)/i)) n
  let direct := ADFinal.total (fun i => ADMultiGate.rate ((n-1)/i)) n
  scan (fun j => entry n plain direct (28+j)) (2+n/2-28)

section
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem first : scan (fun j => row (100+j)) 10 = true := by decide +kernel
private theorem second : scan (fun j => row (110+j)) 10 = true := by decide +kernel
private theorem third : scan (fun j => row (120+j)) 10 = true := by decide +kernel
private theorem fourth : scan (fun j => row (130+j)) 10 = true := by decide +kernel

end

theorem paid (hn : 100 ≤ n) (hu : n ≤ 139) (hm : 28 ≤ h) (cap : h ≤ 1+n/2) :
    ADSharpHigh.Checks n h (cost n h) (n-(h-(39-h))) := by
  have pass : row n = true := by
    by_cases ha : n < 110
    · exact scan_block (f := row) (start := 100) (len := 10) first hn ha
    by_cases hb : n < 120
    · exact scan_block (f := row) (start := 110) (len := 10) second (by omega) hb
    by_cases hc : n < 130
    · exact scan_block (f := row) (start := 120) (len := 10) third (by omega) hc
    exact scan_block (f := row) (start := 130) (len := 10) fourth (by omega) (by omega)
  have hpass := scan_block
    (f := entry n (ADFinal.total (fun i => ADPure.rate ((n-1)/i)) n)
      (ADFinal.total (fun i => ADMultiGate.rate ((n-1)/i)) n))
    (start := 28) (len := 2+n/2-28) (i := h) pass hm (by omega)
  simp only [entry,ADFinal.total_eq] at hpass
  exact ADSharpHigh.test_ok hpass

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 139) (hm : 28 ≤ W.card)
    (large : (StarEarly.active F c).Nonempty → cutoff n ≤ W.card) :
    F.card ≤ szabo n := by
  by_contra! big
  have cap := HeightConclusion.height w big
  have p := ADHeight.cap w (by omega) (by omega)
  have m : 2 ≤ n-(W.card-(39-W.card)) := by omega
  have bill := charge w hr hn hu hm large
  exact big.not_ge (ADSharpHigh.priced_bound w r hk hn (by omega) (by omega)
    bill p m (paid hn hu hm cap))

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 139) (hm : cutoff n ≤ W.card) :
    F.card ≤ szabo n := by
  have height : 28 ≤ W.card := by
    unfold cutoff at hm
    split_ifs at hm <;> omega
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu height (fun _ => hm)
  have h' := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using height) (fun _ => by simpa using hm)
  rwa [reflect_card] at h'

end
end Conjectures.Erdos272.Middle.ADRange
