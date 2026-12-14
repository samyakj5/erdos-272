module

public import LeanNext.ADNine

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular.
The length-six cut with the matching alternative reaches down to
116 at height seven and 104 at height six. Use length five at
height five. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerDirect
open Finset WorstPoint
open scoped Classical

variable {n : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

def cutoff (n : ℕ) := if 116 ≤ n then 7 else if 104 ≤ n then 6 else 5

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private theorem five : ∀ i ∈ range 4, ADNine.test (100+i) 5 5 = true := by decide +kernel
private theorem six : ∀ i ∈ range 12, ADNine.test (104+i) 6 6 = true := by decide +kernel
private theorem seven : ∀ i ∈ range 12, ADNine.test (116+i) 7 6 = true := by decide +kernel

end

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 299) (hm : W.card ≤ cutoff n) :
    F.card ≤ szabo n := by
  obtain ⟨S,hs,hmiss,hcard⟩ := w.others u
  have := r.lower S (mem_avoids.mpr ⟨hs,hmiss⟩)
  by_cases eq : W.card = 3
  · exact TripleEnd.equal_three w r eq hk (by omega) hu
  by_cases low : W.card ≤ 4+(n-92)/12
  · exact UnequalEnd.unequal_three w r hk (by omega) low (by omega) hu
  unfold cutoff at hm
  split_ifs at hm
  · have pass := seven (n-116) (mem_range.mpr (by omega))
    rw [show 116+(n-116)=n by omega,show 7 = W.card by omega] at pass
    exact ADNine.of_test w r hk (by omega) (by omega) (by omega) (by omega) pass
  · have pass := six (n-104) (mem_range.mpr (by omega))
    rw [show 104+(n-104)=n by omega] at pass
    have val : W.card = 6 := by omega
    apply ADNine.of_test (k := 6) w r hk (by omega) (by omega) (by decide) (by omega)
    rwa [val]
  have pass := five (n-100) (mem_range.mpr (by omega))
  rw [show 100+(n-100)=n by omega] at pass
  have val : W.card = 5 := by omega
  apply ADNine.of_test (k := 5) w r hk (by omega) (by omega) (by decide) (by omega)
  rwa [val]

end Conjectures.Erdos272.Middle.ADLowerDirect
