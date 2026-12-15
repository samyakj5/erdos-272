module

public import LeanNext.ADPin
public import LeanNext.ADOuter
public import LeanNext.ADReachNext

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
Select one active step, and allow a general mixed price at each
possible active step. At height seven either an active step of at
least three forces long reach, or only steps one and two need to
be paid. The latter can use the original mixed rate. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMarker
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h i d t : ℕ} {c u : ℤ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem rows : ∀ j ∈ range 16, ∀ a ∈ Icc 2 6, ADOuter.fits 23 (100+j) 7 a := by
  decide +kernel

theorem outside (w : Witness F n c W) (hn : 100 ≤ n) (hu : n ≤ 115) (hm : 7 ≤ W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card := by
  have check := rows (n-100) (mem_range.mpr (by omega))
  rw [show 100+(n-100)=n by omega] at check
  obtain ⟨B,ho,hq,cost⟩ := ADOuter.scaled w hm (by decide) check
  exact ⟨B,ho,hq,by omega⟩

def rate (i d : ℕ) := ADReach.rate (Nat.lcm i d/d)

def fee (n h i t : ℕ) (cap : ℕ → ℕ) (d : ℕ) :=
  let raw := 115*StarEarly.fee n h d
  if d ≤ 6 then
    if d ≤ t then min (cap d - rate i d ((n-1)/d)) raw else 0
  else raw

def expense (n h i t : ℕ) (cap : ℕ → ℕ) :=
  (∑ d ∈ Icc 1 n, rate i d ((n-1)/d)) + ∑ d ∈ Icc 1 n, fee n h i t cap d

def Mixed (F : Family) (n : ℕ) (c : ℤ) (cap : ℕ → ℕ) : Prop :=
  ∀ (B : Finset ℕ) (d : ℕ), d ∈ StarEarly.active F c →
    ADMultiCharge.SlotAt (fun _ => 0) F n c B d (cap d)

theorem through_bound (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (pick : i=0 ∨ i ∈ StarEarly.active F c) (B : Finset ℕ) (hd : 0 < d) {a : ℕ}
    (cover : d ∈ StarEarly.active F c → 115*countAt F c d ≤ a) :
    ADMultiCharge.SlotAt (rate i d) F n c B d a := by
  rcases pick with rfl|act
  · rw [rate,show Nat.lcm 0 d = 0 by simp,Nat.zero_div]
    exact ADWide.through_price w hu B hd cover
  exact ADReach.through_price w hu B hd (ADReach.right_of_active w hr act hd) cover

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n) (hu : n ≤ 115)
    (hm : 7 ≤ W.card) (pick : i=0 ∨ i ∈ StarEarly.active F c)
    (bound : ∀ d ∈ StarEarly.active F c, d ≤ t)
    {cap : ℕ → ℕ} (mixed : Mixed F n c cap) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n W.card i t cap := by
  obtain ⟨B,ho,hq,reserve⟩ := outside w hn hu hm
  refine ADReachNext.aggregateIndexed (rate i) w hn (fee n W.card i t cap) ho hq reserve ?_ ?_
  · intro j hj
    by_cases act : j ∈ StarEarly.active F c
    case neg => exact through_bound w hr (by omega) pick B hj (fun he => (act he).elim)
    have six := (mem_Icc.mp (mem_filter.mp act).1).2
    simp only [ite_eq_left act,fee,ite_eq_left six,ite_eq_left (bound j act)]
    rcases le_total (cap j - rate i j ((n-1)/j)) (115*StarEarly.fee n W.card j) with a|a
    · rw [min_eq_left a]
      obtain ⟨R,sub,label,hp⟩ := mixed B j act
      dsimp only at hp
      exact ⟨R,sub,label,by omega⟩
    rw [min_eq_right a]
    exact through_bound w hr (by omega) pick B hj
      (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) hj))
  intro j hj
  simp only [fee,ite_eq_right (show ¬j ≤ 6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

def test (n h i t : ℕ) (cap : ℕ → ℕ) (M : ℕ) : Bool :=
  let base := ADFinal.total (fun d => rate i d ((n-1)/d)) n
  ADSharpHigh.test n h (base+ADFinal.total (fee n h i t cap) n) M

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 115) (hm : 7 ≤ W.card)
    (pick : i=0 ∨ i ∈ StarEarly.active F c) (bound : ∀ d ∈ StarEarly.active F c, d ≤ t)
    {cap : ℕ → ℕ} (mixed : Mixed F n c cap) {M : ℕ}
    (price : CoverGraph.Price ((board n).erase c) (CoverGraph.avoidRows F c) M)
    (pos : 2 ≤ M) (ok : test n W.card i t cap M = true) :
    F.card ≤ szabo n := by
  simp only [test,ADFinal.total_eq] at ok
  exact ADSharpHigh.priced_bound w r hk hn (by omega) (by omega)
    (charge w hr hn hu hm pick bound mixed) price pos (ADSharpHigh.test_ok ok)

theorem classic (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299) :
    Mixed F n c (fun _ => 12200) := by
  intro B j act
  obtain ⟨R,sub,label,hp⟩ := ADLowerCharge.mixed_price w hr hu B (fun _ => 0) act
  rw [ite_eq_left act,ite_eq_left act] at hp
  dsimp only at hp
  refine ⟨R,sub,label,?_⟩
  rw [ite_eq_left act]
  omega

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

private theorem seven_rows : ∀ n ∈ Icc 114 115,
    (∀ d ∈ Icc 3 6, ADPin.test n 7 d d = true) ∧
    (∀ i ∈ Icc 0 2, test n 7 i i (fun _ => 12200) (n-4) = true) := by
  decide +kernel

end

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 114 ≤ n) (hu : n ≤ 115) (hm : W.card = 7) :
    F.card ≤ szabo n := by
  obtain ⟨direct,pay⟩ := seven_rows n (mem_Icc.mpr ⟨hn,hu⟩)
  by_cases far : ∃ d ∈ StarEarly.active F c, 3 ≤ d
  · obtain ⟨d,act,large⟩ := far
    have small := (mem_Icc.mp (mem_filter.mp act).1).2
    have ok := direct d (mem_Icc.mpr ⟨large,small⟩)
    rw [← hm] at ok
    exact ADPin.from_test w hr r hk (by omega) (by omega) act act ok
  have top : ∀ d ∈ StarEarly.active F c, d ≤ 2 := by
    intro j hj
    exact le_of_not_gt (fun h => far ⟨j,hj,h⟩)
  obtain ⟨j,hj,hv,hi⟩ : ∃ j ≤ 2, (j=0 ∨ j ∈ StarEarly.active F c) ∧
      ∀ d ∈ StarEarly.active F c, d ≤ j := by
    by_cases ne : (StarEarly.active F c).Nonempty
    · obtain ⟨j,hj,largest⟩ := exists_max_image (StarEarly.active F c) id ne
      exact ⟨j,top j hj,.inr hj,largest⟩
    exact ⟨0,by decide,.inl rfl,fun d hd => (ne ⟨d,hd⟩).elim⟩
  have ok := pay j (mem_Icc.mpr ⟨Nat.zero_le _,hj⟩)
  rw [← hm] at ok
  exact from_test w hr r hk (by omega) hu (by omega) hv hi (classic w hr (by omega))
    (CoreDivisors.price_lt w (by omega)) (by omega) ok

theorem seven (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 114 ≤ n) (hu : n ≤ 115) (hm : W.card = 7) :
    F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADMarker
