module

public import LeanNext.ADResidues
public import LeanNext.ADMixedOne

/-!
Proposition prop:pairs-long in paper/tex/pairs.tex, eq:pairs-window
and eq:pairs-two. Keep the short-cell triangle in each narrow window,
and use the width-112 square estimate at step one. The per-step
argument accepts any certified schedule of mixed prices.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADResidualBound
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open ADReachNext (Valid rate)
open StarIntervalTable (scan scan_sound scan_block)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n h k d : ℕ} {c u : ℤ} {W Y : Block} {C : ℕ → ℕ}

def Schedule (F : Family) (n : ℕ) (c : ℤ) (C : ℕ → ℕ) : Prop :=
  ∀ (B : Finset ℕ) (d : ℕ), d ∈ StarEarly.active F c →
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d (C d)

def extra (C : ℕ → ℕ) (n h k d : ℕ) : ℕ :=
  let raw := 115*StarEarly.fee n h d
  if d ≤ 6 then
    if k = 0 ∨ (d = 4 ∧ (k-1)%2 ≠ 1) ∨
        (d = 5 ∧ (k-1)/2%2 ≠ 1) ∨ (d = 6 ∧ ¬ 4 ≤ k-1) then 0 else
    min (C d-rate k d ((n-1)/d)) raw
  else raw

def expense (C : ℕ → ℕ) (n h k : ℕ) : ℕ :=
  (∑ d ∈ Icc 1 n, rate k d ((n-1)/d)) + ∑ d ∈ Icc 1 n, extra C n h k d

theorem slot (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (hm : 8 ≤ W.card) (schedule : Schedule F n c C) (v : Valid F c k)
    (B : Finset ℕ) (hd : 0 < d) :
    ADMultiCharge.SlotAt (rate k d) F n c B d
      (if d ∈ StarEarly.active F c then extra C n W.card k d else 0) := by
  by_cases act : d ∈ StarEarly.active F c
  case neg => exact ADReachNext.through_price w hr hu v B hd (fun h => (act h).elim)
  have used : ¬ (k = 0 ∨ (d = 4 ∧ (k-1)%2 ≠ 1) ∨
        (d = 5 ∧ (k-1)/2%2 ≠ 1) ∨ (d = 6 ∧ ¬ 4 ≤ k-1)) := by
    rcases v with ⟨_,empty⟩|⟨pos,_,f,g,i⟩
    · exact (empty ⟨d,act⟩).elim
    rintro (hz|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact pos.ne' hz
    · exact h (f.mpr act)
    · exact h (g.mpr act)
    · exact h (i.mpr act)
  have h6 := (mem_Icc.mp (mem_filter.mp act).1).2
  simp only [ite_eq_left act,extra,ite_eq_left h6,ite_eq_right used]
  rcases le_total (C d-rate k d ((n-1)/d)) (115*StarEarly.fee n W.card d) with a|a
  · rw [min_eq_left a]
    obtain ⟨R,sub,label,hp⟩ := schedule B d act
    dsimp only at hp
    exact ⟨R,sub,label,by omega⟩
  rw [min_eq_right a]
  exact ADReachNext.through_price w hr hu v B hd
    (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) hd))

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n)
    (hu : n ≤ 139) (hm : 8 ≤ W.card) (schedule : Schedule F n c C) (v : Valid F c k) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense C n W.card k := by
  obtain ⟨B,ho,hq,reserve⟩ := ADOuter.outside w hn hu hm
  refine ADReachNext.aggregateIndexed (rate k) w hn (extra C n W.card k) ho hq reserve
    (fun _ hd => slot w hr (by omega) hm schedule v B hd) ?_
  intro i hi
  simp only [extra,ite_eq_right (show ¬ i ≤ 6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

def cap (n h d : ℕ) := if d = 1 then 7320 else ADResidues.cap n h d

theorem mixed (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n)
    (hu : n ≤ 113) (hm : 8 ≤ W.card) : Schedule F n c (cap n W.card) := by
  intro B i act
  by_cases one : i = 1
  · rw [cap,ite_eq_left one]
    exact ADMixedOne.slot w hr B act ((Nat.div_le_self _ _).trans (by omega))
  rw [cap,ite_eq_right one]
  exact ADResidues.mixed w hr hn hu hm B act

def entry (C : ℕ → ℕ → ℕ → ℕ) (n k base h : ℕ) : Bool :=
  ADSharpHigh.test n h (base + ADFinal.total (extra (C n h) n h k) n) (n-ADReachSmall.saving h)

def band (C : ℕ → ℕ → ℕ → ℕ) (n k : ℕ) : Bool :=
  let base := ADFinal.total (fun d => rate k d ((n-1)/d)) n
  scan (fun j => entry C n k base (10+j)) 18

def row (C : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : Bool := scan (band C n) 9

theorem from_row {fees : ℕ → ℕ → ℕ → ℕ}
    (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 139)
    (hm : 10 ≤ W.card) (high : W.card ≤ 27)
    (schedule : Schedule F n c (fees n W.card)) (ok : row fees n = true) : F.card ≤ szabo n := by
  obtain ⟨i,hi,v⟩ := ADReachNext.classify F c
  have pass : band fees n i = true := scan_sound (f := band fees n) (len := 9) ok hi
  have check := scan_block
    (f := entry fees n i (ADFinal.total (fun d => rate i d ((n-1)/d)) n))
    (start := 10) (len := 18) (i := W.card) pass hm (by omega)
  simp only [entry,ADFinal.total_eq] at check
  refine ADSharpHigh.priced_bound w r hk hn (by omega) (by omega)
    (charge w hr hn hu (by omega) schedule v) (ADReachSmall.clipped w (by omega) (by omega))
    ?_ (ADSharpHigh.test_ok check)
  unfold ADReachSmall.saving ADSharp.saving
  omega

section
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
private theorem first : scan (fun j => row cap (107+j)) 3 = true := by decide +kernel
private theorem second : scan (fun j => row cap (110+j)) 4 = true := by decide +kernel
end

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 107 ≤ n) (hu : n ≤ 113)
    (hm : 10 ≤ W.card) (high : W.card ≤ 27) : F.card ≤ szabo n := by
  refine from_row (fees := cap) w hr r hk (by omega) (by omega) hm high
    (mixed w hr (by omega) hu (by omega)) ?_
  by_cases low : n < 110
  · exact scan_block (f := row cap) (start := 107) (len := 3) first hn low
  exact scan_block (f := row cap) (start := 110) (len := 4) second (by omega) (by omega)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 107 ≤ n) (hu : n ≤ 113)
    (hm : 10 ≤ W.card) (high : W.card ≤ 27) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm high
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm) (by simpa using high)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADResidualBound
