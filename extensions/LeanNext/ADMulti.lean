module

public import LeanNext.ADMultiDirect
public import LeanNext.ADMultiCharge
public import LeanNext.ADLowerHigh

/-!
Proposition prop:pairs-long in paper/tex/pairs.tex, eq:pairs-two.
At heights ten through twelve, either steps five and six both have
aligned visitors (use ADMultiDirect), or omit the absent charge.
At larger heights the charge can include all six steps. A single
aligned visitor at any early step enables the reduced through rate
simultaneously at every step.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMulti
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n h k d : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

/-- Index zero means there is no occupied early aligned step.
An index from one to six specifies a missing step. Index seven
asserts only the existence of some early aligned visitor. -/
def Valid (F : Family) (c : ℤ) (k : ℕ) : Prop :=
  (k = 0 ∧ ¬ (StarEarly.active F c).Nonempty) ∨
  (k ≠ 0 ∧ (StarEarly.active F c).Nonempty ∧ k ∉ StarEarly.active F c)

def rate (k : ℕ) : ℕ → ℕ := if k = 0 then ADPure.rate else ADMultiGate.rate

def price (n h k d : ℕ) : ℕ :=
  let raw := 115*StarEarly.fee n h d
  if d ≤ 6 then
    if k = 0 ∨ k = d then 0 else
    min (min 12200 (8325+5*StarEarly.fee n 3 d) - ADMultiGate.rate ((n-1)/d)) raw
  else raw

def expense (n h k : ℕ) : ℕ :=
  (∑ d ∈ Icc 1 n, rate k ((n-1)/d)) + ∑ d ∈ Icc 1 n, price n h k d

theorem interpolation (w : Witness F n c W) (hr : Right F c)
    (hn : 100 ≤ n) (hu : n ≤ 299) (B : Finset ℕ) (act : d ∈ StarEarly.active F c) :
    ADMultiCharge.Slot F n c B d (8325+5*StarEarly.fee n 3 d-ADMultiGate.rate ((n-1)/d)) := by
  obtain ⟨hd,h6⟩ := mem_Icc.mp (mem_filter.mp act).1
  have eq : longProgressions F 3 d = byStep (regular F) d := by
    unfold longProgressions
    exact filter_true_of_mem (fun _ hi => (mem_regular.mp (mem_byStep.mp hi).1).2.2)
  have rows : (roots F c d).card + countAt F c d ≤ StarEarly.fee n 3 d := by
    have bound := step_capacity w (by decide : 2 ≤ 3) hd
    rw [eq] at bound
    rw [countAt,visitors_roots,StarEarly.fee]
    omega
  obtain ⟨R,sub,label,hp⟩ := ADLowCharge.mixed_price w hr hn hu B act
  rw [ite_eq_left act,ite_eq_left act,ADLowCharge.occupied_rate hn h6] at hp
  refine ⟨R,sub,label,?_⟩
  rw [ite_eq_left act]
  omega

theorem slot (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n)
    (hu : n ≤ 299) (hm : 3 ≤ W.card) (v : Valid F c k) (B : Finset ℕ) (hd : 0 < d) :
    ADMultiCharge.SlotAt (rate k) F n c B d
      (if d ∈ StarEarly.active F c then price n W.card k d else 0) := by
  rcases v with ⟨zero,empty⟩|⟨nz,ne,absent⟩
  · rw [rate,ite_eq_left zero]
    exact ADWide.through_price w hu B hd (fun h => (empty ⟨d,h⟩).elim)
  rw [rate,ite_eq_right nz]
  by_cases act : d ∈ StarEarly.active F c
  case neg => exact ADMultiCharge.through_price w hr hu ne B hd (fun h => (act h).elim)
  have h6 := (mem_Icc.mp (mem_filter.mp act).1).2
  have included : ¬(k = 0 ∨ k = d) := by
    rintro (hk|hk)
    · exact nz hk
    exact absent (hk.symm ▸ act)
  rw [ite_eq_left act]
  simp only [price,ite_eq_left h6,ite_eq_right included]
  rcases le_total (min 12200 (8325+5*StarEarly.fee n 3 d) - ADMultiGate.rate ((n-1)/d))
      (115*StarEarly.fee n W.card d) with a|a
  · rw [min_eq_left a]
    rcases le_total 12200 (8325+5*StarEarly.fee n 3 d) with b|b
    · rw [min_eq_left b]
      exact ADMultiCharge.mixed_price w hr hu B act
    rw [min_eq_right b]
    exact interpolation w hr hn hu B act
  rw [min_eq_right a]
  exact ADMultiCharge.through_price w hr hu ne B hd
    (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w hm hd))

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 140 ≤ n) (hu : n ≤ 149)
    (hm : 9 ≤ W.card) (v : Valid F c k) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n W.card k := by
  obtain ⟨B,ho,hq,reserve⟩ := ADLowerHigh.outside w hn hu hm
  refine ADMultiCharge.aggregateAt (rate k) w (by omega) (price n W.card k) ho hq reserve
    (fun _ hd => slot w hr (by omega) (by omega) (by omega) v B hd) ?_
  intro i hi
  simp only [price,ite_eq_right (show ¬ i ≤ 6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

private def entry (n k base h : ℕ) : Bool :=
  ADSharpHigh.test n h (base + ADFinal.total (price n h k) n) (n-ADLowerHigh.saving h)

private def feeBand (n k start len : ℕ) : Bool :=
  let base := ADFinal.total (fun d => rate k ((n-1)/d)) n
  scan (fun j => entry n k base (start+j)) len

private def row (n : ℕ) : Bool :=
  feeBand n 0 10 18 && (feeBand n 7 13 15 && (feeBand n 5 10 3 && feeBand n 6 10 3))

section
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
private theorem block1 : scan (fun j => row (140+j)) 5 = true := by decide +kernel
private theorem block2 : scan (fun j => row (145+j)) 5 = true := by decide +kernel
end

private theorem row_ok (hn : 140 ≤ n) (hu : n ≤ 149) :
    feeBand n 0 10 18 = true ∧ feeBand n 7 13 15 = true ∧
    feeBand n 5 10 3 = true ∧ feeBand n 6 10 3 = true := by
  have pass : row n = true := by
    by_cases low : n < 145
    · exact scan_block (f := row) (start := 140) (len := 5) block1 hn low
    exact scan_block (f := row) (start := 145) (len := 5) block2 (by omega) (by omega)
  simpa only [row,Bool.and_eq_true] using pass

private theorem paid {s t : ℕ} (pass : feeBand n k s t = true) (lo : s ≤ h) (hi : h < s+t) :
    ADSharpHigh.Checks n h (expense n h k) (n-ADLowerHigh.saving h) := by
  have check := scan_block
    (f := entry n k (ADFinal.total (fun d => rate k ((n-1)/d)) n))
    (start := s) (len := t) (i := h) pass lo hi
  simp only [entry,ADFinal.total_eq] at check
  exact ADSharpHigh.test_ok check

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 140 ≤ n) (hu : n ≤ 149)
    (hm : 10 ≤ W.card) (cap : W.card ≤ 27) : F.card ≤ szabo n := by
  have usable : 2 ≤ n-ADLowerHigh.saving W.card := by
    unfold ADLowerHigh.saving ADSharp.saving
    omega
  have close {k s t : ℕ} (v : Valid F c k) (pass : feeBand n k s t = true)
      (lo : s ≤ W.card) (hi : W.card < s+t) : F.card ≤ szabo n :=
    ADSharpHigh.priced_bound w r hk (by omega) (by omega) (by omega)
      (charge w hr hn hu (by omega) v) (ADLowerHigh.price w hn hu (by omega))
      usable (paid pass lo hi)
  obtain ⟨empty,full,skip5,skip6⟩ := row_ok hn hu
  by_cases act : (StarEarly.active F c).Nonempty
  case neg => exact close (.inl ⟨rfl,act⟩) empty hm (by omega)
  by_cases high : 13 ≤ W.card
  · have miss : 7 ∉ StarEarly.active F c := by
      intro a
      have := (mem_Icc.mp (mem_filter.mp a).1).2
      omega
    exact close (.inr ⟨by decide,act,miss⟩) full high (by omega)
  by_cases five : 5 ∈ StarEarly.active F c
  case neg => exact close (.inr ⟨by decide,act,five⟩) skip5 hm (by omega)
  by_cases six : 6 ∈ StarEarly.active F c
  case neg => exact close (.inr ⟨by decide,act,six⟩) skip6 hm (by omega)
  exact ADMultiDirect.bound w hr r hk hn hu hm (by omega) five six

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 140 ≤ n) (hu : n ≤ 149)
    (hm : 10 ≤ W.card) (cap : W.card ≤ 27) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm cap
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm) (by simpa using cap)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADMulti
