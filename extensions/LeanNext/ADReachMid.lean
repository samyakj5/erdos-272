module

public import LeanNext.ADSmall
public import LeanNext.ADMixedTight

/-!
Proposition prop:pairs-long in paper/tex/pairs.tex. For the middle
heights and boards of size 130 through 139, pay the first two mixed
grids as before, then use the shorter mixed rectangles through step
six. At height ten distinguish the presence of a step-five visitor:
if present, bound short progressions using their minimum reach.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADReachMid
open Finset WorstPoint ReserveGrid PairAggregate StarNegative CoverGraph
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n h k d : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

def price (n h k d : ℕ) : ℕ :=
  if 3 ≤ d ∧ d ≤ 6 then
    if k = 0 ∨ k = d then 0 else
    min (6000-ADMultiGate.rate ((n-1)/d)) (115*StarEarly.fee n h d)
  else ADMulti.price n h k d

def expense (n h k : ℕ) : ℕ :=
  (∑ d ∈ Icc 1 n, ADMulti.rate k ((n-1)/d)) + ∑ d ∈ Icc 1 n, price n h k d

def Tight (F : Family) (n : ℕ) (c : ℤ) : Prop :=
  ∀ (B : Finset ℕ) (i : ℕ), i ∈ StarEarly.active F c → 3 ≤ i →
    ADMultiCharge.SlotAt (fun _ => 0) F n c B i 6000

theorem slot (w : Witness F n c W) (hr : Right F c)
    (hn : 100 ≤ n) (hu : n ≤ 139) (hm : 3 ≤ W.card) (tight : Tight F n c)
    (v : ADMulti.Valid F c k) (B : Finset ℕ) (hd : 0 < d) :
    ADMultiCharge.SlotAt (ADMulti.rate k) F n c B d
      (if d ∈ StarEarly.active F c then price n W.card k d else 0) := by
  have old := ADMulti.slot w hr hn (by omega) hm v B hd
  by_cases act : d ∈ StarEarly.active F c
  case neg =>
    rw [ite_eq_right act] at old ⊢
    exact old
  by_cases mid : 3 ≤ d ∧ d ≤ 6
  case neg => rwa [price,ite_eq_right mid]
  rcases v with ⟨_,empty⟩|⟨nz,ne,absent⟩
  · exact (empty ⟨d,act⟩).elim
  have included : ¬(k = 0 ∨ k = d) := by
    rintro (hk|hk)
    · exact nz hk
    exact absent (hk.symm ▸ act)
  rw [ADMulti.rate,ite_eq_right nz,ite_eq_left act,price,
    ite_eq_left mid,ite_eq_right included]
  rcases le_total (6000-ADMultiGate.rate ((n-1)/d)) (115*StarEarly.fee n W.card d) with a|a
  · rw [min_eq_left a]
    obtain ⟨R,sub,label,hp⟩ := tight B d act mid.1
    dsimp only at hp
    refine ⟨R,sub,label,?_⟩
    omega
  rw [min_eq_right a]
  exact ADMultiCharge.through_price w hr (by omega) ne B hd
    (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w hm hd))

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 130 ≤ n) (hu : n ≤ 139)
    (hm : 9 ≤ W.card) (tight : Tight F n c) (v : ADMulti.Valid F c k) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n W.card k := by
  obtain ⟨B,ho,hq,reserve⟩ := ADSmall.outside w hn hu hm
  refine ADMultiCharge.aggregateAt (ADMulti.rate k) w (by omega) (price n W.card k) ho hq reserve
    (fun _ hd => slot w hr (by omega) hu (by omega) tight v B hd) ?_
  intro i hi
  rw [price,ite_eq_right (by omega : ¬(3 ≤ i ∧ i ≤ 6))]
  simp only [ADMulti.price,ite_eq_right (show ¬ i ≤ 6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

theorem clipped (w : Witness F n c W) (hu : n ≤ 149) (hm : 5 ≤ W.card) :
    Price ((board n).erase c) (avoidRows F c) (n-ADLowerHigh.saving W.card) := by
  unfold ADLowerHigh.saving
  rcases le_total (W.card-(39-W.card)) (ADSharp.saving W.card) with h|h
  · rw [max_eq_left h]
    exact ADSharp.cap w hm (by omega)
  rw [max_eq_right h]
  have h4 : 4 ≤ ADSharp.saving W.card := le_max_left _ _
  exact ADHeight.cap w (by omega) hu

private def entry (n k base h : ℕ) : Bool :=
  ADSharpHigh.test n h (base + ADFinal.total (price n h k) n) (n-ADLowerHigh.saving h)

private def feeBand (n k start len : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADMulti.rate k ((n-1)/d)) n
  scan (fun j => entry n k base (start+j)) len

private def row (n : ℕ) : Bool :=
  feeBand n 0 10 18 && (feeBand n 7 11 17 &&
    (feeBand n 5 10 1 && ADMultiDirect.test n 10 10 5 5))

section
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
private theorem block1 : scan (fun j => row (130+j)) 5 = true := by decide +kernel
private theorem block2 : scan (fun j => row (135+j)) 5 = true := by decide +kernel
end

private theorem row_ok (hn : 130 ≤ n) (hu : n ≤ 139) :
    feeBand n 0 10 18 = true ∧ feeBand n 7 11 17 = true ∧
    feeBand n 5 10 1 = true ∧ ADMultiDirect.test n 10 10 5 5 = true := by
  have pass : row n = true := by
    by_cases low : n < 135
    · exact scan_block (f := row) (start := 130) (len := 5) block1 hn low
    exact scan_block (f := row) (start := 135) (len := 5) block2 (by omega) (by omega)
  simpa only [row,Bool.and_eq_true] using pass

private theorem paid {s t : ℕ} (pass : feeBand n k s t = true) (lo : s ≤ h) (hi : h < s+t) :
    ADSharpHigh.Checks n h (expense n h k) (n-ADLowerHigh.saving h) := by
  have check := scan_block
    (f := entry n k (ADFinal.total (fun d => ADMulti.rate k ((n-1)/d)) n))
    (start := s) (len := t) (i := h) pass lo hi
  simp only [entry,ADFinal.total_eq] at check
  exact ADSharpHigh.test_ok check

theorem from_tight (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 130 ≤ n) (hu : n ≤ 139)
    (hm : 10 ≤ W.card) (cap : W.card ≤ 27) (tight : Tight F n c) : F.card ≤ szabo n := by
  have usable : 2 ≤ n-ADLowerHigh.saving W.card := by
    unfold ADLowerHigh.saving ADSharp.saving
    omega
  have close {k s t : ℕ} (v : ADMulti.Valid F c k) (pass : feeBand n k s t = true)
      (lo : s ≤ W.card) (hi : W.card < s+t) : F.card ≤ szabo n :=
    ADSharpHigh.priced_bound w r hk (by omega) (by omega) (by omega)
      (charge w hr hn hu (by omega) tight v) (clipped w (by omega) (by omega))
      usable (paid pass lo hi)
  obtain ⟨empty,full,skip,direct⟩ := row_ok hn hu
  by_cases act : (StarEarly.active F c).Nonempty
  case neg => exact close (.inl ⟨rfl,act⟩) empty hm (by omega)
  by_cases high : 11 ≤ W.card
  · have miss : 7 ∉ StarEarly.active F c := by
      intro a
      have := (mem_Icc.mp (mem_filter.mp a).1).2
      omega
    exact close (.inr ⟨by decide,act,miss⟩) full high (by omega)
  by_cases five : 5 ∈ StarEarly.active F c
  case neg => exact close (.inr ⟨by decide,act,five⟩) skip hm (by omega)
  apply ADMultiDirect.from_test w hr r hk (by omega) (by omega) five five
    (by decide : 3 ≤ 10) hm
  rwa [show W.card = 10 by omega]

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 130 ≤ n) (hu : n ≤ 139)
    (hm : 10 ≤ W.card) (cap : W.card ≤ 27) : F.card ≤ szabo n := by
  refine from_tight w hr r hk hn hu hm cap ?_
  intro B i act hd
  exact ADMixedTight.slot w hr (by omega) hu (by omega) B act hd

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 130 ≤ n) (hu : n ≤ 139)
    (hm : 10 ≤ W.card) (cap : W.card ≤ 27) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm cap
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm) (by simpa using cap)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADReachMid
