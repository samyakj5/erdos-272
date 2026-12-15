module

public import LeanNext.ADEndBand
public import LeanNext.ADNarrowLow

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-two.
At height six distinguish occupied visitor steps individually from
two through six. Every occupied index has zero obstruction cost.
Use a seventh or eighth step according to the remaining obstruction
costs. Occupancy at either later index forces the direct estimate. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADSixth
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open ADSeries (Occupied Vacant)
open ADResidualBound (Schedule)
open ADNarrowBound (Valid rate through_price)
open ADNarrowData (cap)
open ADEndBand (direct)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n h k d g z : ℕ} {c u : ℤ} {W Y : Block} {C pay : ℕ → ℕ}

theorem slot (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (hm : 6 ≤ W.card) (schedule : Schedule F n c C) (v : Valid F c k)
    (B : Finset ℕ) (hd : 0 < d) :
    ADMultiCharge.SlotAt (rate k d) F n c B d
      (if d ∈ StarEarly.active F c then ADNarrowBound.extra C n W.card k d else 0) := by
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
  simp only [ite_eq_left act,ADNarrowBound.extra,ite_eq_left h6,ite_eq_right used]
  rcases le_total (C d-rate k d ((n-1)/d)) (115*StarEarly.fee n W.card d) with a|a
  · rw [min_eq_left a]
    obtain ⟨R,sub,label,hp⟩ := schedule B d act
    dsimp only at hp
    exact ⟨R,sub,label,by omega⟩
  rw [min_eq_right a]
  exact through_price w hr hu v B hd
    (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) hd))

def fee (C : ℕ → ℕ) (n h k g d : ℕ) :=
  if 6 < d ∧ d ≤ g then 0 else ADNarrowBound.extra C n h k d

def expense (C : ℕ → ℕ) (n h k g z : ℕ) :=
  (∑ i ∈ Icc 1 n, rate k i ((n-1)/i)) + (∑ i ∈ Icc 1 n, fee C n h k g i) + 5*z

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n)
    (hu : n ≤ 299) (hm : 6 ≤ W.card) (schedule : Schedule F n c C) (v : Valid F c k)
    (hg : 6 ≤ g) (room : g ≤ n) (vacant : Vacant F c g)
    (cap : ∀ d ∈ ADSeries.outside F c g, countAt F c d ≤ pay d)
    (test : ADSeries.fits n g z pay) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense C n W.card k g z := by
  obtain ⟨B,ho,hq,reserve⟩ := ADSeries.scaled w cap test
  refine ADSeries.aggregateIndexed (rate k) w hn hg room vacant (fee C n W.card k g)
    ho hq reserve ?_ ?_
  · intro i hi
    have pick := slot w hr hu hm schedule v B hi
    by_cases act : i ∈ StarEarly.active F c
    · have six := (mem_Icc.mp (mem_filter.mp act).1).2
      rwa [fee,ite_eq_right (show ¬(6 < i ∧ i ≤ g) by omega)]
    rw [ite_eq_right act] at pick ⊢
    exact pick
  intro i hi
  simp only [fee,ite_eq_right (show ¬(6 < i ∧ i ≤ g) by omega),
    ADNarrowBound.extra,ite_eq_right (show ¬ i ≤ 6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

def test (C : ℕ → ℕ) (n h k g z : ℕ) : Bool :=
  let base := ADFinal.total (fun i => rate k i ((n-1)/i)) n
  ADSharpHigh.test n h (base + ADFinal.total (fee C n h k g) n + 5*z)
    (n-ADReachSmall.saving h)

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 113) (hm : 6 ≤ W.card)
    (size : W.card ≤ n-2) (schedule : Schedule F n c C) (v : Valid F c k)
    (hg : 6 ≤ g) (room : g ≤ n) (vacant : Vacant F c g)
    (cap : ∀ d ∈ ADSeries.outside F c g, countAt F c d ≤ pay d)
    (reserve : ADSeries.fits n g z pay) (ok : test C n W.card k g z = true) :
    F.card ≤ szabo n := by
  simp only [test,ADFinal.total_eq] at ok
  refine ADSharpHigh.priced_bound w r hk hn (by omega) (by omega)
    (charge w hr hn (by omega) hm schedule v hg room vacant cap reserve)
    (ADReachSmall.clipped w (by omega) (by omega)) ?_ (ADSharpHigh.test_ok ok)
  unfold ADReachSmall.saving ADSharp.saving
  omega

def flagged (k d : ℕ) : Prop :=
  0 < k ∧ ((d=2 ∧ (k-1)%2=1) ∨ (d=3 ∧ (k-1)/2%2=1) ∨ (d=4 ∧ (k-1)/4%2=1) ∨
    (d=5 ∧ (k-1)/8%2=1) ∨ (d=6 ∧ 16 ≤ k-1))

instance (k d : ℕ) : Decidable (flagged k d) := by unfold flagged; infer_instance

theorem occupied (v : Valid F c k) (flag : flagged k d) : Occupied F c d := by
  obtain ⟨pos,flag⟩ := flag
  rcases v with ⟨e,_⟩|⟨_,_,b,t,f,g,i⟩
  · omega
  have act : d ∈ StarEarly.active F c := by
    rcases flag with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · exact b.mp h
    · exact t.mp h
    · exact f.mp h
    · exact g.mp h
    exact i.mp h
  exact (mem_filter.mp act).2

def outer (n k d : ℕ) := if flagged k d then 0 else StarEarly.fee n 6 d

def depth (k : ℕ) :=
  if flagged k 4 ∨ k = 4 then 8 else 7

def deficit (n k : ℕ) :=
  if flagged k 4 then 520 else if flagged k 6 then 0 else
    if k = 4 then 1200 else if n = 101 then 1100 else 1000

def entry (n k : ℕ) : Prop :=
  (ADSeries.fits n (depth k) (deficit n k) (outer n k) ∧
    test (ADNarrowData.cap n 6) n 6 k (depth k) (deficit n k) = true) ∨
  ∃ a ∈ Icc 2 6, flagged k a ∧ ∃ b ∈ Icc a 6, flagged k b ∧ direct n 6 a b

instance (n k : ℕ) : Decidable (entry n k) := by unfold entry; infer_instance

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

private theorem later : ∀ n ∈ Icc 100 103, ∀ d ∈ Icc 7 8, direct n 6 d d :=
  by decide +kernel

private theorem first : ∀ n ∈ Icc 100 101, ∀ k ∈ range 33, entry n k := by decide +kernel
private theorem last : ∀ n ∈ Icc 102 103, ∀ k ∈ range 33, entry n k := by decide +kernel

end

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 103)
    (hm : W.card = 6) : F.card ≤ szabo n := by
  obtain ⟨i,hi,v⟩ := ADNarrowBound.classify F c
  have ok : entry n i := by
    by_cases lo : n ≤ 101
    · exact first n (mem_Icc.mpr ⟨hn,lo⟩) i (mem_range.mpr hi)
    exact last n (mem_Icc.mpr ⟨by omega,hu⟩) i (mem_range.mpr hi)
  unfold entry at ok
  rcases or_comm.mp ok with ⟨a,_,fa,b,_,fb,good⟩|⟨reserve,pass⟩
  · exact ADEndBand.from_direct w hr r hk hn (by omega) (by omega) (occupied v fa)
      (occupied v fb) (by rw [hm]; exact good)
  have schedule : Schedule F n c (ADNarrowData.cap n W.card) :=
    fun B _ act => ADNarrowLow.mixed w hr hn hu (by omega) (by omega) B act
  have bounds : 6 ≤ depth i ∧ depth i ≤ 8 := by unfold depth; split <;> decide
  by_contra! big
  refine big.not_ge (from_test w hr r hk hn (by omega) (by omega) (by omega) schedule v
    bounds.1 (by omega) ?_ ?_ reserve (by rw [hm]; exact pass))
  · intro d hd occ
    have := mem_Icc.mp hd
    exact big.not_ge (ADEndBand.from_direct w hr r hk hn (by omega) (by omega) occ occ
      (by rw [hm]; exact later n (mem_Icc.mpr ⟨hn,hu⟩) d (mem_Icc.mpr (by omega))))
  intro d hd
  obtain ⟨range,miss,_⟩ := mem_filter.mp hd
  have ne : ¬ flagged i d := fun f => miss (occupied v f).1
  rw [outer,ite_eq_right ne]
  exact ADSmall.visit_price w (by omega) (by decide) (mem_Icc.mp range).1

end
end Conjectures.Erdos272.Middle.ADSixth
