module

public import LeanNext.ADNarrowData
public import LeanNext.ADResidualBound

/-!
Proposition prop:pairs-long and (eq:pairs-two) of paper/tex/pairs.tex
on boards 100 through 106. Distinguish all active visitor steps from
two through six. If any step is occupied, step one can also be charged
without affecting the minimum reach. Only feasible masks need a price.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADNarrowBound
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open ADResidualBound (Schedule)
open StarIntervalTable (scan scan_sound scan_block)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n h k d : ℕ} {c u : ℤ} {W Y : Block} {C : ℕ → ℕ}

/-- Zero is the empty mask. Otherwise the five bits of k−1 specify
exactly the occupied steps from two through six. -/
def Valid (F : Family) (c : ℤ) (k : ℕ) : Prop :=
  (k = 0 ∧ ¬ (StarEarly.active F c).Nonempty) ∨
  (0 < k ∧ (StarEarly.active F c).Nonempty ∧
    ((k-1)%2 = 1 ↔ 2 ∈ StarEarly.active F c) ∧
    ((k-1)/2%2 = 1 ↔ 3 ∈ StarEarly.active F c) ∧
    ((k-1)/4%2 = 1 ↔ 4 ∈ StarEarly.active F c) ∧
    ((k-1)/8%2 = 1 ↔ 5 ∈ StarEarly.active F c) ∧
    (16 ≤ k-1 ↔ 6 ∈ StarEarly.active F c))

set_option maxHeartbeats 4000000 in
theorem classify (F : Family) (c : ℤ) : ∃ k < 33, Valid F c k := by
  by_cases act : (StarEarly.active F c).Nonempty
  case neg => exact ⟨0,by decide,.inl ⟨rfl,act⟩⟩
  refine ⟨1 + (if 2 ∈ StarEarly.active F c then 1 else 0) +
    (if 3 ∈ StarEarly.active F c then 2 else 0) +
    (if 4 ∈ StarEarly.active F c then 4 else 0) +
    (if 5 ∈ StarEarly.active F c then 8 else 0) +
    (if 6 ∈ StarEarly.active F c then 16 else 0),
    by split_ifs <;> decide,.inr ⟨by split_ifs <;> decide,act,?_⟩⟩
  by_cases a : 2 ∈ StarEarly.active F c <;> by_cases b : 3 ∈ StarEarly.active F c <;>
    by_cases f : 4 ∈ StarEarly.active F c <;> by_cases g : 5 ∈ StarEarly.active F c <;>
    by_cases i : 6 ∈ StarEarly.active F c <;> simp [a,b,f,g,i]

def reach (k d : ℕ) : ℕ :=
  if k = 0 then 0 else max 1 (max (if (k-1)%2 = 1 then Nat.lcm 2 d / d else 0)
    (max (if (k-1)/2%2 = 1 then Nat.lcm 3 d / d else 0)
      (max (if (k-1)/4%2 = 1 then Nat.lcm 4 d / d else 0)
        (max (if (k-1)/8%2 = 1 then Nat.lcm 5 d / d else 0)
          (if 16 ≤ k-1 then Nat.lcm 6 d / d else 0)))))

def rate (k d : ℕ) := ADReach.rate (reach k d)

def extra (C : ℕ → ℕ) (n h k d : ℕ) : ℕ :=
  let raw := 115*StarEarly.fee n h d
  if d ≤ 6 then
    if k = 0 ∨ (d = 2 ∧ (k-1)%2 ≠ 1) ∨ (d = 3 ∧ (k-1)/2%2 ≠ 1) ∨
        (d = 4 ∧ (k-1)/4%2 ≠ 1) ∨ (d = 5 ∧ (k-1)/8%2 ≠ 1) ∨
        (d = 6 ∧ ¬ 16 ≤ k-1) then 0 else
    min (C d-rate k d ((n-1)/d)) raw
  else raw

def expense (C : ℕ → ℕ) (n h k : ℕ) : ℕ :=
  (∑ d ∈ Icc 1 n, rate k d ((n-1)/d)) + ∑ d ∈ Icc 1 n, extra C n h k d

set_option maxHeartbeats 1000000 in
theorem through_price (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (v : Valid F c k) (B : Finset ℕ) (hd : 0 < d) {a : ℕ}
    (cover : d ∈ StarEarly.active F c → 115*countAt F c d ≤ a) :
    ADMultiCharge.SlotAt (rate k d) F n c B d a := by
  rcases v with ⟨rfl,_⟩|⟨pos,act,b,t,f,g,i⟩
  · exact ADWide.through_price w hu B hd cover
  refine ADReach.through_price (s := reach k d) w hu B hd ?_ cover
  intro p hp
  have one := ADMultiGate.positive w hr act hd p hp
  have two : (↑(if (k-1)%2 = 1 then Nat.lcm 2 d / d else 0) : ℤ) ≤ p.2 := by
    split
    next h => exact ADReach.right_of_active w hr (b.mp h) hd p hp
    omega
  have three : (↑(if (k-1)/2%2 = 1 then Nat.lcm 3 d / d else 0) : ℤ) ≤ p.2 := by
    split
    next h => exact ADReach.right_of_active w hr (t.mp h) hd p hp
    omega
  have four : (↑(if (k-1)/4%2 = 1 then Nat.lcm 4 d / d else 0) : ℤ) ≤ p.2 := by
    split
    next h => exact ADReach.right_of_active w hr (f.mp h) hd p hp
    omega
  have five : (↑(if (k-1)/8%2 = 1 then Nat.lcm 5 d / d else 0) : ℤ) ≤ p.2 := by
    split
    next h => exact ADReach.right_of_active w hr (g.mp h) hd p hp
    omega
  have six : (↑(if 16 ≤ k-1 then Nat.lcm 6 d / d else 0) : ℤ) ≤ p.2 := by
    split
    next h => exact ADReach.right_of_active w hr (i.mp h) hd p hp
    omega
  rw [reach,ite_eq_right pos.ne']
  omega

theorem slot (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (hm : 8 ≤ W.card) (schedule : Schedule F n c C) (v : Valid F c k)
    (B : Finset ℕ) (hd : 0 < d) :
    ADMultiCharge.SlotAt (rate k d) F n c B d
      (if d ∈ StarEarly.active F c then extra C n W.card k d else 0) := by
  by_cases act : d ∈ StarEarly.active F c
  case neg => exact through_price w hr hu v B hd (fun h => (act h).elim)
  have used : ¬ (k = 0 ∨ (d = 2 ∧ (k-1)%2 ≠ 1) ∨ (d = 3 ∧ (k-1)/2%2 ≠ 1) ∨
      (d = 4 ∧ (k-1)/4%2 ≠ 1) ∨ (d = 5 ∧ (k-1)/8%2 ≠ 1) ∨
      (d = 6 ∧ ¬ 16 ≤ k-1)) := by
    rcases v with ⟨_,empty⟩|⟨pos,_,b,t,f,g,i⟩
    · exact (empty ⟨d,act⟩).elim
    rintro (hz|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact pos.ne' hz
    · exact h (b.mpr act)
    · exact h (t.mpr act)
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
  exact through_price w hr hu v B hd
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

/-- The largest occupied step, defaulting to one when the mask is empty. -/
private def lastStep (k : ℕ) : ℕ :=
  if 16 ≤ k-1 then 6 else if (k-1)/8%2 = 1 then 5 else if (k-1)/4%2 = 1 then 4
  else if (k-1)/2%2 = 1 then 3 else if (k-1)%2 = 1 then 2 else 1

private theorem fit (w : Witness F n c W) (hr : Right F c)
    (act : d ∈ StarEarly.active F c) : W.card * d ≤ n-1 := by
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,_,_,win,_⟩ :=
    PairWindow.aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) ∅
  have room := StarWidths.room w.point d
  have low := win.pos
  have high := win.upper
  have last := win.bound
  have first := win.firstSize
  exact (Nat.le_div_iff_mul_le hd1).mp (by omega)

private theorem possible (w : Witness F n c W) (hr : Right F c)
    (hn : 100 ≤ n) (high : W.card ≤ 27) (v : Valid F c k) :
    W.card * lastStep k ≤ n-1 := by
  rcases v with ⟨rfl,_⟩|⟨_,_,b,t,f,g,i⟩
  · change W.card * 1 ≤ n-1
    omega
  unfold lastStep
  split
  next h6 => exact fit w hr (i.mp h6)
  split
  next h5 => exact fit w hr (g.mp h5)
  split
  next h4 => exact fit w hr (f.mp h4)
  split
  next h3 => exact fit w hr (t.mp h3)
  split
  next h2 => exact fit w hr (b.mp h2)
  omega

private def entry (n k base h : ℕ) : Bool :=
  if h * lastStep k ≤ n-1 then
    ADSharpHigh.test n h
      (base + ADFinal.total (extra (ADNarrowData.cap n h) n h k) n)
      (n-ADReachSmall.saving h)
  else true

private def band (n k : ℕ) : Bool :=
  let base := ADFinal.total (fun d => rate k d ((n-1)/d)) n
  scan (fun j => entry n k base (10+j)) 18

private def row (n : ℕ) : Bool := scan (band n) 33

section
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
private theorem n100 : row 100 = true := by decide +kernel
private theorem n101 : row 101 = true := by decide +kernel
private theorem n102 : row 102 = true := by decide +kernel
private theorem n103 : row 103 = true := by decide +kernel
private theorem n104 : row 104 = true := by decide +kernel
private theorem n105 : row 105 = true := by decide +kernel
private theorem n106 : row 106 = true := by decide +kernel
end

private theorem rows (hn : 100 ≤ n) (hu : n ≤ 106) : row n = true := by
  have range : n = 100 ∨ n = 101 ∨ n = 102 ∨ n = 103 ∨ n = 104 ∨ n = 105 ∨ n = 106 := by omega
  rcases range with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n100
  · exact n101
  · exact n102
  · exact n103
  · exact n104
  · exact n105
  exact n106

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 106)
    (hm : 10 ≤ W.card) (high : W.card ≤ 27) : F.card ≤ szabo n := by
  obtain ⟨i,hi,v⟩ := classify F c
  have pass : band n i = true := scan_sound (f := band n) (len := 33) (rows hn hu) hi
  have check := scan_block
    (f := entry n i (ADFinal.total (fun d => rate i d ((n-1)/d)) n))
    (start := 10) (len := 18) (i := W.card) pass hm (by omega)
  have ok := possible w hr hn high v
  simp only [entry,ite_eq_left ok,ADFinal.total_eq] at check
  have schedule : Schedule F n c (ADNarrowData.cap n W.card) := by
    intro B j act
    exact ADNarrowData.mixed w hr hn hu hm B act
  refine ADSharpHigh.priced_bound w r hk hn (by omega) (by omega)
    (charge w hr hn (by omega) (by omega) schedule v) (ADReachSmall.clipped w (by omega) (by omega))
    ?_ (ADSharpHigh.test_ok check)
  unfold ADReachSmall.saving ADSharp.saving
  omega

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 106)
    (hm : 10 ≤ W.card) (high : W.card ≤ 27) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm high
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm) (by simpa using high)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADNarrowBound
