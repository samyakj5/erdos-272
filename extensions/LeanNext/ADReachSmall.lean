module

public import LeanNext.ADReachNext
public import LeanNext.ADMixedTwo
public import LeanNext.ADOuter
public import LeanNext.ADClip

/-!
Proposition prop:pairs-long in paper/tex/pairs.tex, eq:pairs-two and
lem:pairs-clipped. From step two onward the available width permits
a finer mixed price. At step three and later one can also use the
bound for width 46. Preserve the reach forced by steps four to six.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADReachSmall
open Finset WorstPoint ReserveGrid PairAggregate StarNegative CoverGraph
open ADReachNext (Valid rate)
open StarIntervalTable (scan scan_sound scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n h k d : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

def cap (n h d : ℕ) : ℕ :=
  if d = 1 then 12200 else if d = 2 then ADMixedTwo.cost ((n-1)/d)
  else min (if 9 ≤ h then 5620 else 6000) (ADMixedTwo.cost ((n-1)/d))

theorem mixed (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n)
    (hu : n ≤ 123) (hm : 8 ≤ W.card) (B : Finset ℕ) (act : d ∈ StarEarly.active F c) :
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d (cap n W.card d) := by
  by_cases one : d = 1
  · rw [cap,ite_eq_left one]
    obtain ⟨R,sub,label,hp⟩ := ADLowerCharge.mixed_price w hr (by omega) B (fun _ => 0) act
    rw [ite_eq_left act,ite_eq_left act] at hp
    dsimp only at hp
    refine ⟨R,sub,label,?_⟩
    rw [ite_eq_left act]
    omega
  have hd := (mem_Icc.mp (mem_filter.mp act).1).1
  have width : (n-1)/d ≤ 69 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mpr (by omega))
  have hp := ADMixedTwo.slot w hr hm B act width
  rw [cap,ite_eq_right one]
  by_cases two : d = 2
  · rwa [ite_eq_left two]
  rw [ite_eq_right two]
  rcases le_total (if 9 ≤ W.card then 5620 else 6000) (ADMixedTwo.cost ((n-1)/d)) with h|h
  · rw [min_eq_left h]
    split
    next high => exact ADMixedTight.slot5620 w hr hn (by omega) high B act (by omega)
    exact ADMixedTight.slotAny w hr (by omega) B act (by omega)
  rwa [min_eq_right h]

def price (n h k d : ℕ) : ℕ :=
  let raw := 115*StarEarly.fee n h d
  if d ≤ 6 then
    if k = 0 ∨ (d = 4 ∧ (k-1)%2 ≠ 1) ∨
        (d = 5 ∧ (k-1)/2%2 ≠ 1) ∨ (d = 6 ∧ ¬ 4 ≤ k-1) then 0 else
    min (cap n h d-rate k d ((n-1)/d)) raw
  else raw

def expense (n h k : ℕ) : ℕ :=
  (∑ d ∈ Icc 1 n, rate k d ((n-1)/d)) + ∑ d ∈ Icc 1 n, price n h k d

theorem slot (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n)
    (hu : n ≤ 123) (hm : 8 ≤ W.card) (v : Valid F c k) (B : Finset ℕ) (hd : 0 < d) :
    ADMultiCharge.SlotAt (rate k d) F n c B d
      (if d ∈ StarEarly.active F c then price n W.card k d else 0) := by
  by_cases act : d ∈ StarEarly.active F c
  case neg => exact ADReachNext.through_price w hr (by omega) v B hd (fun h => (act h).elim)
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
  simp only [ite_eq_left act,price,ite_eq_left h6,ite_eq_right used]
  rcases le_total (cap n W.card d-rate k d ((n-1)/d)) (115*StarEarly.fee n W.card d) with a|a
  · rw [min_eq_left a]
    obtain ⟨R,sub,label,hp⟩ := mixed w hr hn hu hm B act
    dsimp only at hp
    exact ⟨R,sub,label,by omega⟩
  rw [min_eq_right a]
  exact ADReachNext.through_price w hr (by omega) v B hd
    (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) hd))

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n)
    (hu : n ≤ 123) (hm : 8 ≤ W.card) (v : Valid F c k) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n W.card k := by
  obtain ⟨B,ho,hq,reserve⟩ := ADOuter.outside w hn (by omega) hm
  refine ADReachNext.aggregateIndexed (rate k) w hn (price n W.card k) ho hq reserve
    (fun _ hd => slot w hr hn hu hm v B hd) ?_
  intro i hi
  simp only [price,ite_eq_right (show ¬ i ≤ 6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

def saving (h : ℕ) := max (ADSharp.saving h) (h-(34-h))

theorem clipped (w : Witness F n c W) (hu : n ≤ 149) (hm : 5 ≤ W.card) :
    Price ((board n).erase c) (avoidRows F c) (n-saving W.card) := by
  unfold saving
  rcases le_total (W.card-(34-W.card)) (ADSharp.saving W.card) with h|h
  · rw [max_eq_left h]
    exact ADSharp.cap w hm (by omega)
  rw [max_eq_right h]
  have h4 : 4 ≤ ADSharp.saving W.card := le_max_left _ _
  exact ADClip.cap w (by omega) hu

private def entry (n k base h : ℕ) : Bool :=
  ADSharpHigh.test n h (base + ADFinal.total (price n h k) n) (n-saving h)

private def band (n k : ℕ) : Bool :=
  let base := ADFinal.total (fun d => rate k d ((n-1)/d)) n
  scan (fun j => entry n k base (10+j)) 18

private def row (n : ℕ) : Bool := scan (band n) 9

section
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
private theorem first : scan (fun j => row (114+j)) 3 = true := by decide +kernel
private theorem second : scan (fun j => row (117+j)) 3 = true := by decide +kernel
private theorem third : scan (fun j => row (120+j)) 4 = true := by decide +kernel
end

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 114 ≤ n) (hu : n ≤ 123)
    (hm : 10 ≤ W.card) (high : W.card ≤ 27) : F.card ≤ szabo n := by
  obtain ⟨i,hi,v⟩ := ADReachNext.classify F c
  have ok : row n = true := by
    by_cases low : n < 117
    · exact scan_block (f := row) (start := 114) (len := 3) first hn low
    by_cases mid : n < 120
    · exact scan_block (f := row) (start := 117) (len := 3) second (by omega) mid
    exact scan_block (f := row) (start := 120) (len := 4) third (by omega) (by omega)
  have pass : band n i = true := scan_sound (f := band n) (len := 9) ok hi
  have check := scan_block
    (f := entry n i (ADFinal.total (fun d => rate i d ((n-1)/d)) n))
    (start := 10) (len := 18) (i := W.card) pass hm (by omega)
  simp only [entry,ADFinal.total_eq] at check
  refine ADSharpHigh.priced_bound w r hk (by omega) (by omega) (by omega)
    (charge w hr (by omega) hu (by omega) v) (clipped w (by omega) (by omega))
    ?_ (ADSharpHigh.test_ok check)
  unfold saving ADSharp.saving
  omega

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 114 ≤ n) (hu : n ≤ 123)
    (hm : 10 ≤ W.card) (high : W.card ≤ 27) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm high
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm) (by simpa using high)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADReachSmall
