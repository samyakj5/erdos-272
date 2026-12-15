module

public import LeanNext.LargeHeightCap
public import LeanNext.ADMixedOne
public import LeanNext.ADResidues

/-!
Proposition lg:high in paper/tex/large.tex and the reservation in
paper/tex/pairs.tex, eq:pairs-window. At positive occupancy use the
better through charge at every step. The suffix and triangle charges
apply to every step whose actual board width is small enough.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightAnySharp
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open UnequalHigh (pairCount pair_eq exceptional)
open LargeHeightCap (saving iterate)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n h d : ℕ} {F : Family} {c x : ℤ} {W Y : Block} {B : Finset ℕ}

theorem outside (w : Witness F n c W) (hn : 100 ≤ n) (hu : n ≤ 299)
    (hm : 17 ≤ W.card) (cut : 4+(n-92)/12 < W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ d ∈ StarEarly.outside F c, countAt F c d) ≤ 100*(blockPool n c B).card := by
  by_cases a : n ≤ 139
  · exact ADOuter.outside w hn a (by omega)
  by_cases b : n ≤ 149
  · exact ADLowerHigh.outside w (by omega) b (by omega)
  by_cases e : n ≤ 159
  · exact ADSharpHigh.outside w (by omega) e (by omega)
  by_cases g : n ≤ 219
  · exact ADMidBlock.outside w (by omega) g (by omega)
  by_cases k : n ≤ 259
  · obtain ⟨C,ho,hq,left⟩ := ADLowerBlock.reserve_outside w (by omega) k (by omega)
    exact ⟨C,ho,hq,by omega⟩
  obtain ⟨C,ho,hq,left⟩ := ADBlock.reserve_outside w (by omega) hu (by omega)
  exact ⟨C,ho,hq,by omega⟩

def ceiling (v h : ℕ) : ℕ :=
  if v ≤ 69 then min (ADMixedTwo.cost v) (ADResidues.newCharge v h)
  else if v ≤ 112 then 7320 else 12200

theorem mixed (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (hm : 17 ≤ W.card) (B : Finset ℕ) (act : d ∈ StarEarly.active F c) :
    ADMultiCharge.Slot F n c B d
      (ceiling ((n-1)/d) W.card - ADMultiGate.rate ((n-1)/d)) := by
  have absorb {a : ℕ} (cost : ADMultiCharge.SlotAt (fun _ => 0) F n c B d a) :
      ADMultiCharge.Slot F n c B d (a-ADMultiGate.rate ((n-1)/d)) := by
    obtain ⟨R,sub,label,hp⟩ := cost
    dsimp only at hp
    exact ⟨R,sub,label,by omega⟩
  unfold ceiling
  split
  next small =>
    rcases le_total (ADMixedTwo.cost ((n-1)/d)) (ADResidues.newCharge ((n-1)/d) W.card) with h|h
    · rw [min_eq_left h]
      exact absorb (ADMixedTwo.slot w hr (by omega) B act small)
    rw [min_eq_right h]
    exact absorb (ADResidues.step_price w hr (by omega) B act small)
  split
  next mid => exact absorb (ADMixedOne.slot w hr B act mid)
  exact ADMultiCharge.mixed_price w hr hu B act

def extra (n h : ℕ) (live : Bool) (d : ℕ) : ℕ :=
  let v := (n-1)/d
  let price := 115*StarEarly.fee n h d
  if d ≤ 6 then
    if live = true ∧ h ≤ v then min (ceiling v h - ADMultiGate.rate v) price else 0
  else price

def throughRate (live : Bool) : ℕ → ℕ := if live then ADMultiGate.rate else ADPure.rate

theorem slot (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (hm : 17 ≤ W.card) (B : Finset ℕ) (hd : 0 < d) {flag : Bool}
    (mark : flag = true ↔ (StarEarly.active F c).Nonempty) :
    ADMultiCharge.SlotAt (throughRate flag) F n c B d
      (if d ∈ StarEarly.active F c then extra n W.card flag d else 0) := by
  by_cases pos : flag = true
  case neg =>
    rw [throughRate,ite_eq_right pos]
    exact ADWide.through_price w hu B hd (fun h => (pos (mark.mpr ⟨d,h⟩)).elim)
  rw [throughRate,ite_eq_left pos]
  by_cases act : d ∈ StarEarly.active F c
  case neg =>
    exact ADMultiCharge.through_price w hr hu (mark.mp pos) B hd (fun h => (act h).elim)
  obtain ⟨hd6,ha,hv⟩ := mem_filter.mp act
  obtain ⟨α,p,q,β,l,r,_,_,win,_⟩ :=
    PairWindow.aligned_window w.good w.inside w.point hd ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have height : W.card ≤ (n-1)/d := by
    have pa := win.firstSize
    have p1 := win.pos
    have p2 := win.upper
    have top := win.bound
    have room := StarWidths.room w.point d
    omega
  simp only [ite_eq_left act,extra,ite_eq_left (mem_Icc.mp hd6).2,
    ite_eq_left (And.intro pos height)]
  rcases le_total (ceiling ((n-1)/d) W.card - ADMultiGate.rate ((n-1)/d))
      (115*StarEarly.fee n W.card d) with h|h
  · rw [min_eq_left h]
    exact mixed w hr hu hm B act
  rw [min_eq_right h]
  exact ADMultiCharge.through_price w hr hu (mark.mp pos) B hd
    (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) hd))

def amount (n h : ℕ) (flag : Bool) :=
  ADFinal.total (fun d => throughRate flag ((n-1)/d)) n + ADFinal.total (extra n h flag) 18

def expense (n h : ℕ) := max (amount n h false) (amount n h true)

theorem oriented (w : Witness F n c W) (hr : Right F c)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hm : 17 ≤ W.card)
    (cut : 4+(n-92)/12 < W.card) :
    HighAvoid.Charge F n c (expense n W.card) := by
  obtain ⟨B,ho,hq,reserve⟩ := outside w hn hu hm cut
  let flag := decide (StarEarly.active F c).Nonempty
  have mark : flag = true ↔ (StarEarly.active F c).Nonempty := by simp [flag]
  have cost := ADMultiCharge.aggregateAt (throughRate flag) w hn (extra n W.card flag)
    ho hq reserve (fun _ hd => slot w hr hu hm B hd mark) (by
      intro i hi
      simp only [extra,ite_eq_right (show ¬ i ≤ 6 by omega)]
      exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega)))
  have close : ∑ d ∈ Icc 1 18, extra n W.card flag d =
      ∑ d ∈ Icc 1 n, extra n W.card flag d := by
    apply sum_subset
    · intro i hi
      have := mem_Icc.mp hi
      exact mem_Icc.mpr (by omega)
    intro i hi absent
    have low := (mem_Icc.mp hi).1
    have big : 18 < i := by
      by_contra! bad
      exact absent (mem_Icc.mpr ⟨low,bad⟩)
    have width : (n-1)/i < 16 :=
      (Nat.div_lt_iff_lt_mul (show 0 < i by omega)).mpr (by omega)
    simp only [extra,ite_eq_right (show ¬ i ≤ 6 by omega),StarEarly.fee,capacity,
      ite_eq_left (show (n-1)/i+1 < W.card by omega),Nat.zero_div,Nat.mul_zero]
  have total : amount n W.card flag ≤ expense n W.card := by
    unfold expense
    cases flag
    · exact le_max_left _ _
    exact le_max_right _ _
  rw [amount,ADFinal.total_eq,ADFinal.total_eq,close] at total
  exact cost.trans (Nat.add_le_add_left total _)

end
end Conjectures.Erdos272.Middle.LargeHeightAnySharp
