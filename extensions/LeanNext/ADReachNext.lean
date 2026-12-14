module

public import LeanNext.ADReach
public import LeanNext.ADReachMid

/-!
Proposition prop:pairs-long and eq:pairs-two in paper/tex/pairs.tex.
The through prices are now indexed by the actual step, since the
intersection forced by each aligned visitor depends on divisibility.
Record which of steps four, five and six are occupied. In the one
case where the payment fails, use the direct two-visitor count.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADReachNext
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open StarIntervalTable (scan scan_sound scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n h k d : ℕ} {F : Family} {W Y : Block} {c u : ℤ} {B : Finset ℕ}

set_option maxHeartbeats 800000 in
/-- The indexed version of the payment argument. Charge all through rates
and charge visitor fees only on the occupied steps and after step six. -/
theorem aggregateIndexed (Q : ℕ → ℕ → ℕ) (w : Witness F n c W) (hn : 100 ≤ n)
    (P : ℕ → ℕ) (ho : Witnessed F c B) (hq : quota n c B = 0)
    (reserve : 115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card)
    (pick : ∀ d : ℕ, 0 < d → ADMultiCharge.SlotAt (Q d) F n c B d
      (if d ∈ StarEarly.active F c then P d else 0))
    (tail : ∀ i, 6 < i → 115*countAt F c i ≤ P i) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + ((∑ i ∈ Icc 1 n, Q i ((n-1)/i)) + ∑ i ∈ Icc 1 n, P i) := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
          100*(PairCells.assigned F c B d R).card ≤
        100*R.card + Q d ((n-1)/d) + (if d ∈ StarEarly.active F c then P d else 0) := by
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
  have pure : (∑ i ∈ live n B, Q i ((n-1)/i)) ≤
      ∑ i ∈ Icc 1 n, Q i ((n-1)/i) := sum_le_sum_of_subset (filter_subset ..)
  have ledger := global_count w.good w.inside w.point ho hk
  rw [hq,source] at ledger
  have steps := steps_count w.inside
  simp_rw [← visitors_roots F c,sum_add_distrib] at steps
  have all (d : ℕ) (_hd : d ∈ Icc 1 n) :
      115*countAt F c d + (if d ∈ StarEarly.active F c then P d else 0) ≤
        115*(if d ≤ 6 then countAt F c d else 0) + P d := by
    by_cases hd : d ≤ 6
    · rw [ite_eq_left hd]
      split <;> omega
    have inactive : d ∉ StarEarly.active F c := fun ha => hd (mem_Icc.mp (mem_filter.mp ha).1).2
    rw [ite_eq_right inactive,ite_eq_right hd]
    have := tail d (by omega)
    omega
  have incl : StarEarly.active F c ⊆ Icc 1 n := sub.trans (filter_subset ..)
  have six : (Icc 1 n).filter (fun i => i ≤ 6) = Icc 1 6 := by
    ext i
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  have later := sum_le_sum all
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr incl,← sum_filter,six] at later
  have split := StarEarly.split_early F c
  unfold early at split
  unfold countAt at sums later split reserve
  omega

/-- Zero denotes no aligned visitors. Otherwise the three low bits of
k−1 record occupation at steps four, five, six, in that order. -/
def Valid (F : Family) (c : ℤ) (k : ℕ) : Prop :=
  (k = 0 ∧ ¬ (StarEarly.active F c).Nonempty) ∨
  (0 < k ∧ (StarEarly.active F c).Nonempty ∧
    ((k-1)%2 = 1 ↔ 4 ∈ StarEarly.active F c) ∧
    ((k-1)/2%2 = 1 ↔ 5 ∈ StarEarly.active F c) ∧
    (4 ≤ k-1 ↔ 6 ∈ StarEarly.active F c))

theorem classify (F : Family) (c : ℤ) : ∃ k < 9, Valid F c k := by
  by_cases act : (StarEarly.active F c).Nonempty
  case neg => exact ⟨0,by decide,.inl ⟨rfl,act⟩⟩
  refine ⟨1 + (if 4 ∈ StarEarly.active F c then 1 else 0) +
    (if 5 ∈ StarEarly.active F c then 2 else 0) +
    (if 6 ∈ StarEarly.active F c then 4 else 0),
    by split_ifs <;> decide,.inr ⟨by split_ifs <;> decide,act,?_⟩⟩
  by_cases f : 4 ∈ StarEarly.active F c <;> by_cases g : 5 ∈ StarEarly.active F c <;>
    by_cases i : 6 ∈ StarEarly.active F c <;> simp [f,g,i]

def reach (k d : ℕ) : ℕ :=
  if k = 0 then 0 else max 1 (max (if (k-1)%2 = 1 then Nat.lcm 4 d / d else 0)
    (max (if (k-1)/2%2 = 1 then Nat.lcm 5 d / d else 0)
      (if 4 ≤ k-1 then Nat.lcm 6 d / d else 0)))

def rate (k d : ℕ) := ADReach.rate (reach k d)

def price (n h k d : ℕ) : ℕ :=
  let raw := 115*StarEarly.fee n h d
  if d ≤ 6 then
    if k = 0 ∨ (d = 4 ∧ (k-1)%2 ≠ 1) ∨
        (d = 5 ∧ (k-1)/2%2 ≠ 1) ∨ (d = 6 ∧ ¬ 4 ≤ k-1) then 0 else
    min ((if 3 ≤ d then 5620 else 12200)-rate k d ((n-1)/d)) raw
  else raw

def expense (n h k : ℕ) : ℕ :=
  (∑ d ∈ Icc 1 n, rate k d ((n-1)/d)) + ∑ d ∈ Icc 1 n, price n h k d

theorem through_price (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (v : Valid F c k) (B : Finset ℕ) (hd : 0 < d) {a : ℕ}
    (cover : d ∈ StarEarly.active F c → 115*countAt F c d ≤ a) :
    ADMultiCharge.SlotAt (rate k d) F n c B d a := by
  rcases v with ⟨rfl,_⟩|⟨pos,act,f,g,i⟩
  · exact ADWide.through_price w hu B hd cover
  refine ADReach.through_price (s := reach k d) w hu B hd ?_ cover
  intro p hp
  have one := ADMultiGate.positive w hr act hd p hp
  have four : (↑(if (k-1)%2 = 1 then Nat.lcm 4 d / d else 0) : ℤ) ≤ p.2 := by
    split
    next h => exact ADReach.right_of_active w hr (f.mp h) hd p hp
    omega
  have five : (↑(if (k-1)/2%2 = 1 then Nat.lcm 5 d / d else 0) : ℤ) ≤ p.2 := by
    split
    next h => exact ADReach.right_of_active w hr (g.mp h) hd p hp
    omega
  have six : (↑(if 4 ≤ k-1 then Nat.lcm 6 d / d else 0) : ℤ) ≤ p.2 := by
    split
    next h => exact ADReach.right_of_active w hr (i.mp h) hd p hp
    omega
  rw [reach,ite_eq_right pos.ne']
  omega

theorem slot (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n)
    (hu : n ≤ 139) (hm : 9 ≤ W.card) (v : Valid F c k) (B : Finset ℕ) (hd : 0 < d) :
    ADMultiCharge.SlotAt (rate k d) F n c B d
      (if d ∈ StarEarly.active F c then price n W.card k d else 0) := by
  by_cases act : d ∈ StarEarly.active F c
  case neg => exact through_price w hr (by omega) v B hd (fun h => (act h).elim)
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
  rcases le_total ((if 3 ≤ d then 5620 else 12200)-rate k d ((n-1)/d))
      (115*StarEarly.fee n W.card d) with a|a
  · rw [min_eq_left a]
    by_cases mid : 3 ≤ d
    · rw [ite_eq_left mid]
      obtain ⟨R,sub,label,hp⟩ := ADMixedTight.slot5620 w hr hn hu hm B act mid
      dsimp only at hp
      exact ⟨R,sub,label,by omega⟩
    rw [ite_eq_right mid]
    obtain ⟨R,sub,label,hp⟩ := ADLowerCharge.mixed_price w hr (by omega) B (fun _ => 0) act
    rw [ite_eq_left act,ite_eq_left act] at hp
    dsimp only at hp
    refine ⟨R,sub,label,?_⟩
    rw [ite_eq_left act]
    omega
  rw [min_eq_right a]
  exact through_price w hr (by omega) v B hd
    (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) hd))

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 124 ≤ n)
    (hu : n ≤ 139) (hm : 9 ≤ W.card) (v : Valid F c k) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n W.card k := by
  obtain ⟨B,ho,hq,reserve⟩ := ADSmall.outside_nine w hn hu hm
  refine aggregateIndexed (rate k) w (by omega) (price n W.card k) ho hq reserve
    (fun _ hd => slot w hr (by omega) hu hm v B hd) ?_
  intro i hi
  simp only [price,ite_eq_right (show ¬ i ≤ 6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

private def entry (n k base h : ℕ) : Bool :=
  if k = 8 ∧ h = 10 then ADMultiDirect.test n h h 5 6 else
    ADSharpHigh.test n h (base + ADFinal.total (price n h k) n) (n-ADLowerHigh.saving h)

private def band (n k : ℕ) : Bool :=
  let base := ADFinal.total (fun d => rate k d ((n-1)/d)) n
  scan (fun j => entry n k base (10+j)) 18

private def row (n : ℕ) : Bool := scan (band n) 9

section
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
private theorem first : scan (fun j => row (124+j)) 3 = true := by decide +kernel
private theorem second : scan (fun j => row (127+j)) 3 = true := by decide +kernel
end

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 124 ≤ n) (hu : n ≤ 129)
    (hm : 10 ≤ W.card) (cap : W.card ≤ 27) : F.card ≤ szabo n := by
  obtain ⟨i,hi,v⟩ := classify F c
  have ok : row n = true := by
    by_cases low : n < 127
    · exact scan_block (f := row) (start := 124) (len := 3) first hn low
    exact scan_block (f := row) (start := 127) (len := 3) second (by omega) (by omega)
  have pass : band n i = true := scan_sound (f := band n) (len := 9) ok hi
  have check := scan_block
    (f := entry n i (ADFinal.total (fun d => rate i d ((n-1)/d)) n))
    (start := 10) (len := 18) (i := W.card) pass hm (by omega)
  unfold entry at check
  split at check
  next direct =>
    obtain ⟨rfl,_⟩ := direct
    rcases v with ⟨no,_⟩|⟨_,_,_,five,six⟩
    · omega
    exact ADMultiDirect.from_test w hr r hk (by omega) (by omega)
      (five.mp (by decide)) (six.mp (by decide)) (by omega : 3 ≤ W.card) le_rfl check
  simp only [ADFinal.total_eq] at check
  refine ADSharpHigh.priced_bound w r hk (by omega) (by omega) (by omega)
    (charge w hr hn (by omega) (by omega) v) (ADReachMid.clipped w (by omega) (by omega))
    ?_ (ADSharpHigh.test_ok check)
  unfold ADLowerHigh.saving ADSharp.saving
  omega

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 124 ≤ n) (hu : n ≤ 129)
    (hm : 10 ≤ W.card) (cap : W.card ≤ 27) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm cap
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm) (by simpa using cap)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADReachNext
