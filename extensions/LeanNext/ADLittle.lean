module

public import LeanNext.ADEndBand
public import LeanNext.ADNarrowLow

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-two.
On 100 through 103 points use the narrower mixed price in each of the
six early slots. An aligned fourth step cannot be an obstruction. This
exclusion avoids paying for the same step twice at height seven. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLittle
open Finset WorstPoint ReserveGrid StarNegative
open ADSeries (Occupied)
open ADNarrowData (cap)
open ADBottom (flag)
open ADEndBand (direct)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n h k d : ℕ} {c u : ℤ} {W Y : Block}

def deficit (n h k : ℕ) :=
  if h ≠ 7 ∨ flag k 4 then 0 else if n = 101 then 400 else if n = 103 then 225 else 0

def pay (n h k d : ℕ) :=
  if d = 4 ∧ flag k 4 then 0 else StarEarly.fee n h d

def backup (n h k : ℕ) : Prop :=
  direct n h 7 7 ∨ (∃ i ∈ Icc 4 6, flag k i ∧ direct n h i 7) ∨
    (n = 101 ∧ h = 9 ∧ flag k 5)

instance (n h k : ℕ) : Decidable (backup n h k) := by unfold backup; infer_instance

def entry (n h k : ℕ) : Prop :=
  ADSeventh.test (ADNarrowData.cap n h) n h k 6 0 = true ∨
    (ADSeventh.test (ADNarrowData.cap n h) n h k 7 (deficit n h k) = true ∧ backup n h k) ∨
    ADBottom.entry n h k

instance (n h k : ℕ) : Decidable (entry n h k) := by unfold entry; infer_instance

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

private theorem six : ∀ n ∈ Icc 100 103, ADSeries.fits n 6 0 (StarEarly.fee n 6) :=
  by decide +kernel

private theorem seven : ∀ n ∈ Icc 100 103, ∀ h ∈ Icc 7 9, ∀ k ∈ range 9,
    ADSeries.fits n 7 (deficit n h k) (pay n h k) := by decide +kernel

private theorem lower : ∀ n ∈ Icc 100 101, ∀ h ∈ Icc 7 9, ∀ k ∈ range 9,
    entry n h k := by decide +kernel
private theorem upper : ∀ n ∈ Icc 102 103, ∀ h ∈ Icc 7 9, ∀ k ∈ range 9,
    entry n h k := by decide +kernel

end

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 103)
    (hm : 7 ≤ W.card) (top : W.card ≤ 9)
    (clean : n ≠ 101 ∨ W.card ≠ 9 ∨ ¬ Occupied F c 5 ∨ ¬ Occupied F c 7) :
    F.card ≤ szabo n := by
  obtain ⟨i,hi,v⟩ := ADReachNext.classify F c
  have schedule : ADResidualBound.Schedule F n c (ADNarrowData.cap n W.card) :=
    fun B _ act => ADNarrowLow.mixed w hr hn hu (by omega) top B act
  have ok : entry n W.card i := by
    by_cases lo : n ≤ 101
    · exact lower n (mem_Icc.mpr ⟨hn,lo⟩) W.card (mem_Icc.mpr ⟨hm,top⟩) i (mem_range.mpr hi)
    exact upper n (mem_Icc.mpr ⟨by omega,hu⟩) W.card (mem_Icc.mpr ⟨hm,top⟩) i (mem_range.mpr hi)
  rcases ok with pass|⟨pass,back⟩|easy
  · refine ADSeventh.from_test w hr r hk hn (by omega) (by omega) (by omega) schedule v
      (by decide) (by omega) ?_ ?_ (six n (mem_Icc.mpr ⟨hn,hu⟩)) pass
    · intro d hd
      have := mem_Icc.mp hd
      omega
    intro d hd
    exact ADSmall.visit_price w (by omega) (by decide) (mem_Icc.mp (mem_filter.mp hd).1).1
  · by_cases occ : Occupied F c 7
    · have active {a : ℕ} (f : flag i a) : Occupied F c a :=
        (mem_filter.mp (ADBottom.flag_active v f)).2
      rcases back with single|⟨a,_,f,dual⟩|⟨en,eh,f⟩
      · exact ADEndBand.from_direct w hr r hk hn (by omega) (by omega) occ occ single
      · exact ADEndBand.from_direct w hr r hk hn (by omega) (by omega) (active f) occ dual
      rcases clean with notN|notH|noFive|noSeven
      · exact (notN en).elim
      · exact (notH eh).elim
      · exact (noFive (active f)).elim
      exact (noSeven occ).elim
    refine ADSeventh.from_test w hr r hk hn (by omega) (by omega) (by omega) schedule v
      (by decide) (by omega) ?_ ?_ (seven n (mem_Icc.mpr ⟨hn,hu⟩)
        W.card (mem_Icc.mpr ⟨hm,top⟩) i (mem_range.mpr hi)) pass
    · intro d hd
      have := mem_Icc.mp hd
      rwa [show d = 7 by omega]
    intro d hd
    obtain ⟨range,miss,_⟩ := mem_filter.mp hd
    have ne : ¬ (d = 4 ∧ flag i 4) := by
      rintro ⟨rfl,f⟩
      exact miss (mem_filter.mp (ADBottom.flag_active v f)).2.1
    rw [pay,ite_eq_right ne]
    exact StarEarly.visit_fee w (by omega) (mem_Icc.mp range).1
  exact ADBottom.from_entry w hr r hk hn (by omega) (by omega) (by omega) v easy

end
end Conjectures.Erdos272.Middle.ADLittle
