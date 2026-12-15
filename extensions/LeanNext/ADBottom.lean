module

public import LeanNext.ADResidualBound
public import LeanNext.ADPin

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
At heights six and seven use the mixed estimate with two extra
columns of width. The first two obstructions still pay the reserve.
Check all combinations of active steps four, five and six. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADBottom
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open ADReachNext (Valid rate)
open ADResidualBound (Schedule expense)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n h k d : ℕ} {c u : ℤ} {W Y : Block} {C : ℕ → ℕ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem rows : ∀ j ∈ range 14, ∀ a ∈ Icc 2 6, ADOuter.fits 23 (100+j) 6 a := by
  decide +kernel

theorem outside (w : Witness F n c W) (hn : 100 ≤ n) (hu : n ≤ 113) (hm : 6 ≤ W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card := by
  have check := rows (n-100) (mem_range.mpr (by omega))
  rw [show 100+(n-100)=n by omega] at check
  obtain ⟨B,ho,hq,cost⟩ := ADOuter.scaled w hm (by decide) check
  exact ⟨B,ho,hq,by omega⟩

theorem narrow (w : Witness F n c W) (hr : Right F c) (hm : 6 ≤ W.card)
    (B : Finset ℕ) (act : d ∈ StarEarly.active F c) (width : (n-1)/d ≤ 67) :
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d (ADMixedTwo.cost ((n-1)/d+2)) := by
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp act
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have hp := price.trans (ADMixedTwo.corrected_small feasible hm (StarWidths.room w.point d) width)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

def cap (n h d : ℕ) :=
  if 8 ≤ h then ADResidualBound.cap n h d else if d=1 then 7320 else
    if d=2 then ADMixedTwo.cost ((n-1)/d+2) else min 6000 (ADMixedTwo.cost ((n-1)/d+2))

theorem mixed (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n)
    (hu : n ≤ 113) (hm : 6 ≤ W.card) : Schedule F n c (cap n W.card) := by
  intro B i act
  unfold cap
  by_cases high : 8 ≤ W.card
  · rw [ite_eq_left high]
    exact ADResidualBound.mixed w hr hn hu high B i act
  rw [ite_eq_right high]
  by_cases one : i=1
  · rw [ite_eq_left one]
    exact ADMixedOne.slot w hr B act ((Nat.div_le_self _ _).trans (by omega))
  rw [ite_eq_right one]
  have hi := (mem_Icc.mp (mem_filter.mp act).1).1
  have width : (n-1)/i ≤ 67 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (show 0 < i by omega)).mpr (by omega))
  have old := narrow w hr hm B act width
  by_cases two : i=2
  · rwa [ite_eq_left two]
  rw [ite_eq_right two]
  rcases le_total 6000 (ADMixedTwo.cost ((n-1)/i+2)) with a|a
  · rw [min_eq_left a]
    exact ADMixedTight.slotAny w hr (by omega) B act (by omega)
  rwa [min_eq_right a]

theorem slot (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (hm : 6 ≤ W.card) (schedule : Schedule F n c C) (v : Valid F c k)
    (B : Finset ℕ) (hd : 0 < d) :
    ADMultiCharge.SlotAt (rate k d) F n c B d
      (if d ∈ StarEarly.active F c then ADResidualBound.extra C n W.card k d else 0) := by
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
  simp only [ite_eq_left act,ADResidualBound.extra,ite_eq_left h6,ite_eq_right used]
  rcases le_total (C d-rate k d ((n-1)/d)) (115*StarEarly.fee n W.card d) with a|a
  · rw [min_eq_left a]
    obtain ⟨R,sub,label,hp⟩ := schedule B d act
    dsimp only at hp
    exact ⟨R,sub,label,by omega⟩
  rw [min_eq_right a]
  exact ADReachNext.through_price w hr hu v B hd
    (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) hd))

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n)
    (hu : n ≤ 113) (hm : 6 ≤ W.card) (schedule : Schedule F n c C) (v : Valid F c k) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense C n W.card k := by
  obtain ⟨B,ho,hq,reserve⟩ := outside w hn hu hm
  refine ADReachNext.aggregateIndexed (rate k) w hn (ADResidualBound.extra C n W.card k) ho hq reserve
    (fun _ hd => slot w hr (by omega) hm schedule v B hd) ?_
  intro i hi
  simp only [ADResidualBound.extra,ite_eq_right (show ¬ i ≤ 6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

def fits (n h k : ℕ) : Bool :=
  let base := ADFinal.total (fun d => rate k d ((n-1)/d)) n
  ADResidualBound.entry cap n k base h

theorem from_fit (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 113) (hm : 6 ≤ W.card)
    (size : W.card ≤ n-2) (v : Valid F c k) (ok : fits n W.card k = true) :
    F.card ≤ szabo n := by
  simp only [fits,ADResidualBound.entry,ADFinal.total_eq] at ok
  refine ADSharpHigh.priced_bound w r hk hn (by omega) (by omega)
    (charge w hr hn hu hm (mixed w hr hn hu hm) v) (ADReachSmall.clipped w (by omega) (by omega))
    ?_ (ADSharpHigh.test_ok ok)
  unfold ADReachSmall.saving ADSharp.saving
  omega

def flag (k d : ℕ) : Prop :=
  0 < k ∧ ((d=4 ∧ (k-1)%2=1) ∨ (d=5 ∧ (k-1)/2%2=1) ∨ (d=6 ∧ 4 ≤ k-1))

instance (k d : ℕ) : Decidable (flag k d) := by unfold flag; infer_instance

theorem flag_active (v : Valid F c k) (f : flag k d) : d ∈ StarEarly.active F c := by
  obtain ⟨pos,f⟩ := f
  rcases v with ⟨e,_⟩|⟨_,_,a,b,c'⟩
  · omega
  rcases f with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact a.mp h
  · exact b.mp h
  exact c'.mp h

def entry (n h k : ℕ) : Prop :=
  fits n h k = true ∨ ∃ a ∈ Icc 4 6, flag k a ∧
    ∃ b ∈ Icc a 6, flag k b ∧
      (ADPin.test n h a b = true ∨ ADWidth.test n h h a b = true)

instance (n h k : ℕ) : Decidable (entry n h k) := by unfold entry; infer_instance

theorem from_entry (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 113) (hm : 6 ≤ W.card)
    (room : 2*W.card+6 ≤ n) (v : Valid F c k) (ok : entry n W.card k) :
    F.card ≤ szabo n := by
  rcases ok with cost|⟨a,_,fa,b,_,fb,proof⟩
  · exact from_fit w hr r hk hn hu hm (by omega) v cost
  have ha := flag_active v fa
  have hb := flag_active v fb
  rcases proof with pin|width
  · exact ADPin.from_test w hr r hk (by omega) room ha hb pin
  exact ADWidth.from_test w hr r hk hn (by omega) ha hb (by omega : 3 ≤ W.card) le_rfl width

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

private theorem low : ∀ n ∈ Icc 108 110, ∀ h ∈ Icc 7 9, ∀ k ∈ range 9,
    n=109 ∧ h=7 ∧ k=2 ∨ entry n h k := by decide +kernel
private theorem high : ∀ n ∈ Icc 111 113, ∀ h ∈ Icc 7 9, ∀ k ∈ range 9,
    entry n h k := by decide +kernel

end

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 108 ≤ n) (hu : n ≤ 113) (hm : 7 ≤ W.card)
    (top : W.card ≤ 9) (except : n ≠ 109 ∨ W.card ≠ 7) : F.card ≤ szabo n := by
  obtain ⟨i,hi,v⟩ := ADReachNext.classify F c
  apply from_entry w hr r hk (by omega) hu (by omega) (by omega) v
  by_cases small : n ≤ 110
  · have ok := low n (mem_Icc.mpr ⟨hn,small⟩) W.card (mem_Icc.mpr ⟨hm,top⟩) i (mem_range.mpr hi)
    exact ok.resolve_left (by omega)
  exact high n (mem_Icc.mpr ⟨by omega,hu⟩) W.card (mem_Icc.mpr ⟨hm,top⟩) i (mem_range.mpr hi)

theorem split_seven (w : Witness F 109 c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : W.card = 7) (big : szabo 109 < F.card) :
    4 ∈ StarEarly.active F c ∧ 5 ∉ StarEarly.active F c ∧ 6 ∉ StarEarly.active F c := by
  obtain ⟨i,hi,v⟩ := ADReachNext.classify F c
  have ok := low 109 (by decide) 7 (by decide) i (mem_range.mpr hi)
  rcases ok with ⟨_,_,e⟩|paid
  · subst i
    rcases v with ⟨eq,_⟩|⟨_,_,a,b,c'⟩
    · omega
    exact ⟨a.mp (by decide),fun e => (by have := b.mpr e; omega),fun e => (by have := c'.mpr e; omega)⟩
  rw [← hm] at paid
  exact False.elim (big.not_ge (from_entry w hr r hk (by decide) (by decide) (by omega)
    (by omega) v paid))

end
end Conjectures.Erdos272.Middle.ADBottom
