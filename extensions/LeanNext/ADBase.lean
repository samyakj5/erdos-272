module

public import LeanNext.ADThreshold
public import LeanNext.ADMarker

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
Use a step-three marker for the higher avoiders. At heights eight and
nine replace expensive combinations of active steps by the direct
contact count. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADBase
open Finset WorstPoint ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h k : ℕ} {c u : ℤ}

def check (n h k : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADReachNext.rate k d ((n-1)/d)) n
  ADSharpHigh.test n h (base+ADFinal.total (ADReachSmall.price n h k) n) (n-ADReachSmall.saving h)

def entry (n h k : ℕ) : Bool :=
  if h=8 ∧ (k-1)/2%2=1 then ADPin.test n h 5 5
  else if h=8 ∧ k=6 then ADPin.test n h 4 6
  else if h=9 ∧ k=8 then ADPin.test n h 5 6
  else check n h k

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 14000

private theorem short : ∀ n ∈ Icc 114 115, ∀ h ∈ Icc 8 9,
    ∀ k ∈ range 9, entry n h k = true := by decide +kernel

private theorem three : ∀ n ∈ Icc 114 115, ∀ h ∈ Icc 28 38,
    ADMarker.test n h 3 6 (ADReachSmall.cap n h) (n-(h-(34-h))) = true := by decide +kernel

private theorem missing : ∀ n ∈ Icc 114 115, ∀ h ∈ Icc 28 38,
    ADSliver.test n h 3 (n-(h-(34-h))) = true := by decide +kernel

end

theorem paid (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 123) (hm : 8 ≤ W.card)
    (size : W.card ≤ n-2) (v : ADReachNext.Valid F c k)
    (ok : check n W.card k = true) : F.card ≤ szabo n := by
  simp only [check,ADFinal.total_eq] at ok
  refine ADSharpHigh.priced_bound w r hk hn (by omega) (by omega)
    (ADReachSmall.charge w hr hn hu hm v) (ADReachSmall.clipped w (by omega) (by omega))
    ?_ (ADSharpHigh.test_ok ok)
  unfold ADReachSmall.saving ADSharp.saving
  omega

theorem small (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 114 ≤ n) (hu : n ≤ 115)
    (hm : 8 ≤ W.card) (top : W.card ≤ 9) : F.card ≤ szabo n := by
  obtain ⟨i,hi,v⟩ := ADReachNext.classify F c
  have ok := short n (mem_Icc.mpr ⟨hn,hu⟩) W.card (mem_Icc.mpr ⟨hm,top⟩) i (mem_range.mpr hi)
  unfold entry at ok
  split at ok
  next first =>
    rcases v with ⟨eq,_⟩|⟨_,_,_,five,_⟩
    · omega
    exact ADPin.from_test w hr r hk (by omega) (by omega) (five.mp first.2) (five.mp first.2) ok
  split at ok
  next second =>
    rcases v with ⟨eq,_⟩|⟨_,_,four,_,six⟩
    · omega
    exact ADPin.from_test w hr r hk (by omega) (by omega) (four.mp (by omega)) (six.mp (by omega)) ok
  split at ok
  next third =>
    rcases v with ⟨eq,_⟩|⟨_,_,_,five,six⟩
    · omega
    exact ADPin.from_test w hr r hk (by omega) (by omega) (five.mp (by omega)) (six.mp (by omega)) ok
  exact paid w hr r hk (by omega) (by omega) hm (by omega) v ok

theorem marked (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 115) (hm : 28 ≤ W.card)
    (top : W.card ≤ n-2) (a : 3 ∈ StarEarly.active F c)
    (ok : ADMarker.test n W.card 3 6 (ADReachSmall.cap n W.card)
      (n-(W.card-(34-W.card))) = true) : F.card ≤ szabo n := by
  have mixed : ADMarker.Mixed F n c (ADReachSmall.cap n W.card) :=
    fun B _ act => ADReachSmall.mixed w hr hn (by omega) (by omega) B act
  exact ADMarker.from_test w hr r hk hn hu (by omega) (.inr a)
    (fun _ act => (mem_Icc.mp (mem_filter.mp act).1).2) mixed
    (ADClip.cap w (by omega) (by omega)) (by omega) ok

theorem large (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 114 ≤ n) (hu : n ≤ 115) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  by_cases done : (StarEarly.active F c).Nonempty → ADRange.cutoff n ≤ W.card
  · exact ADRange.oriented w hr r hk (by omega) (by omega) hm done
  push Not at done
  obtain ⟨act,shorter⟩ := done
  have ht : W.card ≤ 38 := by
    unfold ADRange.cutoff at shorter
    split_ifs at shorter <;> omega
  by_cases a : 3 ∈ StarEarly.active F c
  · exact marked w hr r hk (by omega) hu hm (by omega) a
      (three n (mem_Icc.mpr ⟨hn,hu⟩) W.card (mem_Icc.mpr ⟨hm,ht⟩))
  exact ADSliver.from_test w hr r hk (by omega) (by omega) (by omega) (.inr ⟨by decide,act,a⟩)
    (ADClip.cap w (by omega) (by omega)) (by omega)
    (missing n (mem_Icc.mpr ⟨hn,hu⟩) W.card (mem_Icc.mpr ⟨hm,ht⟩))

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 114 ≤ n) (hu : n ≤ 115) : F.card ≤ szabo n := by
  by_cases low : W.card ≤ 6
  · apply ADLowerDirect.bound w r hk (by omega) (by omega)
    rwa [ADLowerDirect.cutoff,ite_eq_right (show ¬116 ≤ n by omega),ite_eq_left (show 104 ≤ n by omega)]
  by_cases seven : W.card = 7
  · exact ADMarker.oriented w hr r hk hn hu seven
  by_cases tiny : W.card ≤ 9
  · exact small w hr r hk hn hu (by omega) tiny
  by_cases mid : W.card ≤ 27
  · exact ADReachSmall.bound w r hk hn (by omega) (by omega) mid
  exact large w hr r hk hn hu (by omega)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 114 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases high : 116 ≤ n
  · exact ADThreshold.bound w r hk high hu
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn (by omega)
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn (by omega)
  rwa [reflect_card] at rev

theorem triples (hn : 114 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADBase
