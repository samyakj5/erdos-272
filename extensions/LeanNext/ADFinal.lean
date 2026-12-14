module

public import LeanNext.ADMidConclusion
public import LeanNext.ADPrice
public import LeanNext.ADTen

/-! paper/tex/pairs.tex, Lemma lem:pairs-graph and Propositions
prop:pairs-long and prop:pairs-equal. The first two graph cases
retain the original price. In the last case we can also apply
the clipped two-anchor estimate independently of the bound on triples.
This gives the second-minimum-three conclusion down to size 160. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADFinal
open Finset WorstPoint ReserveGrid CoverGraph UnequalHigh
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n h E M : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

def Checks (n h E M : ℕ) : Prop :=
  let j := (n-1-h).choose 2
  let l := (n-1).choose 2
  2*(E+115*lowBound n) < 230*(n+(n-1)/4) + 15*(2*j) ∧
  2*(E+115*middleBound n) < 230*(n+(n-1)/4) + 15*max (2*j) (l-edgeLimit n-exceptional n) ∧
  2*(E+115*(4*M-4)) < 230*(n+(n-1)/4) + 15*max (2*j) (l-h-exceptional n)

theorem priced_bound (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 100 ≤ n) (hu : n ≤ 299) (high : 5 ≤ W.card)
    (charge : 100*(crooked (through F c)).card + 115*(regular F).card ≤ 100*(n-1).choose 2+E)
    (p : Price ((board n).erase c) (avoidRows F c) M) (hm : 2 ≤ M)
    (checks : Checks n W.card E M) : F.card ≤ szabo n := by
  obtain ⟨first,second,last⟩ := checks
  by_cases many : lowBound n < (avoidRows F c).card
  · by_cases large : middleBound n < (avoidRows F c).card
    · have graph := CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w high) (by omega)
      have tight := CoverGraph.bounds w r hk (by omega) p hm
      exact ADWideGraph.finish w r hk charge tight.1
        (ADWideGraph.saved w (graph.2 large).2) last
    have prices := at_size (by omega) hu
    rw [atSize,Bool.and_eq_true,Bool.and_eq_true] at prices
    have few := edge_bound w r hk high many prices.1.1
    exact ADWideGraph.finish w r hk charge (le_of_not_gt large)
      (ADWideGraph.saved w (show (triples F).card ≤ edgeLimit n by omega)) second
  have root := PairRay.rooted w.good w.inside w.point w.misses
  exact ADWideGraph.finish w r hk charge (le_of_not_gt many) (J := 2*(n-1-W.card).choose 2)
    (by omega) first

def limit (n h : ℕ) := if 44 ≤ h then n-8 else n-4

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => total f j + f (j+1)

theorem total_eq (f : ℕ → ℕ) (j : ℕ) :
    total f j = ∑ d ∈ Icc 1 j, f d := by
  induction j with
  | zero => simp [total]
  | succ j ih => rw [total,ih,sum_Icc_succ_top (by omega)]

def test (n h E M : ℕ) : Bool :=
  let j := pairCount (n-1-h)
  let l := pairCount (n-1)
  let top := 230*(n+(n-1)/4)
  decide (2*(E+115*lowBound n) < top + 15*(2*j)) &&
   (decide (2*(E+115*middleBound n) < top + 15*max (2*j) (l-edgeLimit n-exceptional n)) &&
    decide (2*(E+115*(4*M-4)) < top + 15*max (2*j) (l-h-exceptional n)))

theorem test_ok (pass : test n h E M = true) : Checks n h E M := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,pair_eq] at pass
  exact pass

private def entry (n base h : ℕ) : Bool :=
  test n h (base + total (ADWide.price n h) 18) (limit n h)

private def row (n : ℕ) : Bool :=
  let base := total (fun d => ADPure.rate ((n-1)/d)) n
  scan (fun j => entry n base (11+j)) (2+n/2-11)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem block : scan (fun j => row (160+j)) 4 = true := by decide +kernel

theorem paid (hn : 160 ≤ n) (hu : n ≤ 163) (hm : 11 ≤ h) (cap : h ≤ 1+n/2) :
    Checks n h (ADWide.expense n h) (limit n h) := by
  have pass := scan_block (f := row) (start := 160) (len := 4) block hn (by omega : n < 160+4)
  have hpass := scan_block
    (f := entry n (total (fun d => ADPure.rate ((n-1)/d)) n))
    (start := 11) (len := 2+n/2-11) (i := h) pass hm (by omega)
  simp only [entry,total_eq] at hpass
  exact test_ok hpass

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 160 ≤ n) (hu : n ≤ 163) (hm : 11 ≤ W.card) :
    F.card ≤ szabo n := by
  by_contra! big
  have cost := ADMidConclusion.estimate w hr hn (by omega) (by omega)
  have checks := paid hn hu hm (HeightConclusion.height w big)
  have p : Price ((board n).erase c) (avoidRows F c) (limit n W.card) := by
    unfold limit
    split
    · exact ADPrice.cap w (by omega) hu
    exact CoreDivisors.price_lt w (by omega)
  have m : 2 ≤ limit n W.card := by unfold limit; split <;> omega
  exact big.not_ge (priced_bound w r hk (by omega) (by omega) (by omega) cost p m checks)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 160 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases upper : 164 ≤ n
  · exact ADMidConclusion.bound w r hk upper hu
  have top : n ≤ 163 := by omega
  obtain ⟨S,hs,hmiss,hcard⟩ := w.others u
  have := r.lower S (mem_avoids.mpr ⟨hs,hmiss⟩)
  by_cases eq : W.card = 3
  · exact TripleEnd.equal_three w r eq hk (by omega) hu
  by_cases low : W.card ≤ 4+(n-92)/12
  · exact UnequalEnd.unequal_three w r hk (by omega) low (by omega) hu
  by_cases ten : W.card = 10
  · exact ADTen.bound w r hk hn top ten
  have hm : 11 ≤ W.card := by omega
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn top hm
  have h' := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn top (by simpa using hm)
  rwa [reflect_card] at h'

theorem triples (hn : 160 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADFinal
