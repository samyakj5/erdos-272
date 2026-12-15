module

public import LeanNext.ADReachSmall
public import LeanNext.ADClipHigh
public import LeanNext.ADShortBand

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
Apply mixed costs with the actual step width. At height nine a
step-five visitor already gives a direct bound, so that term can be
omitted. At large heights retaining all six terms suffices. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADSliver
open Finset WorstPoint ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n d h k : ℕ} {c u : ℤ}

def extra (n h k d : ℕ) :=
  let raw := 115*StarEarly.fee n h d
  if d ≤ 6 then
    if k=0 ∨ d=k then 0 else min (ADReachSmall.cap n h d - ADMultiGate.rate ((n-1)/d)) raw
  else raw

def expense (n h k : ℕ) :=
  (∑ d ∈ Icc 1 n, ADMulti.rate k ((n-1)/d)) + ∑ d ∈ Icc 1 n, extra n h k d

theorem absolute (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n) (hu : n ≤ 123)
    (hm : 8 ≤ W.card) (B : Finset ℕ) (act : d ∈ StarEarly.active F c) :
    ADMultiCharge.Slot F n c B d (ADReachSmall.cap n W.card d - ADMultiGate.rate ((n-1)/d)) := by
  obtain ⟨R,hR,label,hp⟩ := ADReachSmall.mixed w hr hn hu hm B act
  dsimp only at hp
  exact ⟨R,hR,label,by omega⟩

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n) (hu : n ≤ 123)
    (hm : 8 ≤ W.card) (v : ADMulti.Valid F c k) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n W.card k := by
  obtain ⟨B,ho,hq,reserve⟩ := ADOuter.outside w hn (by omega) hm
  refine ADMultiCharge.aggregateAt (ADMulti.rate k) w hn (extra n W.card k) ho hq reserve ?_ ?_
  · intro i hi
    rcases v with ⟨zero,empty⟩|⟨nz,ne,absent⟩
    · rw [ADMulti.rate,ite_eq_left zero]
      exact ADWide.through_price w (by omega) B hi (fun h => (empty ⟨i,h⟩).elim)
    rw [ADMulti.rate,ite_eq_right nz]
    by_cases act : i ∈ StarEarly.active F c
    case neg =>
      exact ADMultiCharge.through_price w hr (by omega) ne B hi (fun h => (act h).elim)
    have paid : ¬(k=0 ∨ i=k) := by
      rintro (z|eq)
      · exact nz z
      exact absent (eq ▸ act)
    simp only [ite_eq_left act,extra,ite_eq_left (mem_Icc.mp (mem_filter.mp act).1).2,
      ite_eq_right paid]
    rcases le_total (ADReachSmall.cap n W.card i - ADMultiGate.rate ((n-1)/i))
        (115*StarEarly.fee n W.card i) with a|a
    · rw [min_eq_left a]
      exact absolute w hr hn hu hm B act
    rw [min_eq_right a]
    exact ADMultiCharge.through_price w hr (by omega) ne B hi
      (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) hi))
  intro i hi
  simp only [extra,ite_eq_right (show ¬i≤6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

def test (n h k M : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADMulti.rate k ((n-1)/d)) n
  ADSharpHigh.test n h (base+ADFinal.total (extra n h k) n) M

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 123) (hm : 8 ≤ W.card)
    (v : ADMulti.Valid F c k) {M : ℕ}
    (price : CoverGraph.Price ((board n).erase c) (CoverGraph.avoidRows F c) M)
    (pos : 2 ≤ M) (ok : test n W.card k M = true) :
    F.card ≤ szabo n := by
  simp only [test,ADFinal.total_eq] at ok
  exact ADSharpHigh.priced_bound w r hk hn (by omega) (by omega)
    (charge w hr hn hu hm v) price pos (ADSharpHigh.test_ok ok)

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

private theorem low : ADShortBand.rowEight 116 (ADReachSmall.cap 116 8 2) := by decide +kernel
private theorem mid : ∀ n ∈ Icc 116 123,
    ADWidth.test n 9 9 5 5 = true ∧ test n 9 0 (n-4) = true ∧ test n 9 5 (n-4) = true := by
  decide +kernel
private theorem large1 : ∀ n ∈ Icc 116 118, ∀ h ∈ Icc 28 37,
    test n h 7 (n-(h-(34-h))) = true := by decide +kernel
private theorem large2 : ∀ n ∈ Icc 119 121, ∀ h ∈ Icc 28 37,
    test n h 7 (n-(h-(34-h))) = true := by decide +kernel

end

theorem eight (w : Witness F 116 c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : W.card = 8) : F.card ≤ szabo 116 := by
  refine ADShortBand.eight_at w hr r hk (by decide) (by decide) hm ?_ low
  intro B act
  have hp := absolute w hr (by decide) (by decide) (by omega) B act
  rwa [hm] at hp

theorem nine (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 116 ≤ n) (hu : n ≤ 123) (hm : W.card = 9) :
    F.card ≤ szabo n := by
  obtain ⟨direct,plain,part⟩ := mid n (mem_Icc.mpr ⟨hn,hu⟩)
  by_cases five : 5 ∈ StarEarly.active F c
  · apply ADWidth.from_test (k := 9) w hr r hk (by omega) (by omega) five five (by decide) (by omega)
    rwa [hm]
  rw [← hm] at plain part
  by_cases act : (StarEarly.active F c).Nonempty
  · exact from_test w hr r hk (by omega) hu (by omega) (.inr ⟨by decide,act,five⟩)
      (CoreDivisors.price_lt w (by omega)) (by omega) part
  exact from_test w hr r hk (by omega) hu (by omega) (.inl ⟨rfl,act⟩)
    (CoreDivisors.price_lt w (by omega)) (by omega) plain

theorem large (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 116 ≤ n) (hu : n ≤ 123) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  by_cases top : 122 ≤ n
  · exact ADClipHigh.bound w r hk top (by omega) hm
  by_cases done : (StarEarly.active F c).Nonempty → ADRange.cutoff n ≤ W.card
  · exact ADRange.oriented w hr r hk (by omega) (by omega) hm done
  push Not at done
  obtain ⟨act,short⟩ := done
  have ht : W.card ≤ 37 := by
    unfold ADRange.cutoff at short
    split_ifs at short <;> omega
  have ok : test n W.card 7 (n-(W.card-(34-W.card))) = true := by
    by_cases small : n ≤ 118
    · exact large1 n (mem_Icc.mpr ⟨hn,small⟩) W.card (mem_Icc.mpr ⟨hm,ht⟩)
    exact large2 n (mem_Icc.mpr (by omega)) W.card (mem_Icc.mpr ⟨hm,ht⟩)
  have miss : 7 ∉ StarEarly.active F c := by
    intro hi
    have := (mem_Icc.mp (mem_filter.mp hi).1).2
    omega
  exact from_test w hr r hk (by omega) hu (by omega) (.inr ⟨by decide,act,miss⟩)
    (ADClip.cap w (by omega) (by omega)) (by omega) ok

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 116 ≤ n) (hu : n ≤ 123)
    (hm : W.card = 8 ∨ W.card = 9 ∨ 28 ≤ W.card) : F.card ≤ szabo n := by
  rcases hm with h|h|h
  · by_cases lo : n = 116
    · subst n
      exact eight w hr r hk h
    exact ADShortBand.bound w r hk (by omega) hu (.inl h)
  · exact nine w hr r hk hn hu h
  exact large w hr r hk hn hu h

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 116 ≤ n) (hu : n ≤ 123)
    (hm : W.card = 8 ∨ W.card = 9 ∨ 28 ≤ W.card) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADSliver
