module

public import LeanNext.ADFinal
public import LeanNext.ADSharp

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
Use the clipped price for all three alternatives in Lemma lem:pairs-graph.
The unaligned-row reservation and step cutoffs are also available for
heights below 28. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADSharpHigh
open Finset WorstPoint ReserveGrid CoverGraph UnequalHigh
open PairAggregate (Witnessed)
open StarNegative (countAt)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n h E M d : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rows_checked : ∀ i ∈ range 10, ADMidBlock.rowOK (150+i) := by decide +kernel

theorem outside (w : Witness F n c W) (hn : 150 ≤ n) (hu : n ≤ 159)
    (hm : 4+(n-92)/12 < W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ i ∈ StarEarly.outside F c, countAt F c i) ≤ 100*(blockPool n c B).card := by
  have ok := rows_checked (n-150) (mem_range.mpr (by omega))
  rw [show 150+(n-150) = n by omega] at ok
  obtain ⟨h2,h3,h4,h5,h6⟩ := ok
  have test : ∀ i, 2 ≤ i → i ≤ 6 → ADMidBlock.fits 23 n i := by
    intro i lo hi
    interval_cases i <;> assumption
  obtain ⟨B,ho,hq,p⟩ := ADMidBlock.scaled w hm test
  exact ⟨B,ho,hq,by omega⟩

theorem visit_limit (w : Witness F n c W) (pos : 0 < countAt F c d) :
    d ≤ PairBlockers.limit n W.card := by
  obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (visitors F c d).card from pos)
  obtain ⟨atStep,miss⟩ := mem_avoids.mp hs
  obtain ⟨reg,st⟩ := mem_byStep.mp atStep
  have h := PairBlockers.visitor_step w.inside w.lower w.two (mem_avoids.mpr ⟨reg,miss⟩)
  rwa [st] at h

theorem visits (w : Witness F n c W) (hn : 150 ≤ n) (hu : n ≤ 159)
    (hm : 4+(n-92)/12 < W.card) (hd : 0 < d) :
    countAt F c d ≤ StarEarly.fee n W.card d ∧ (0 < countAt F c d → d ≤ 20) := by
  refine ⟨StarEarly.visit_fee w (by omega) hd,?_⟩
  intro pos
  have h := visit_limit w pos
  have cutoff : PairBlockers.limit n W.card < 21 := by
    rw [PairBlockers.limit,Nat.div_lt_iff_lt_mul (by omega : 0 < W.card-1)]
    omega
  omega

def Checks (n h E M : ℕ) : Prop :=
  let j := (n-1-h).choose 2
  let l := (n-1).choose 2
  2*(E+115*(2*M)) < 230*(n+(n-1)/4) + 15*(2*j) ∧
  2*(E+115*(3*M-2)) < 230*(n+(n-1)/4) + 15*max (2*j) (l-edgeLimit n-exceptional n) ∧
  2*(E+115*(4*M-4)) < 230*(n+(n-1)/4) + 15*max (2*j) (l-h-exceptional n)

theorem priced_bound (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 100 ≤ n) (hu : n ≤ 299) (high : 3 < W.card)
    (charge : 100*(crooked (through F c)).card + 115*(regular F).card ≤ 100*(n-1).choose 2+E)
    (p : Price ((board n).erase c) (avoidRows F c) M) (hm : 2 ≤ M)
    (checks : Checks n W.card E M) : F.card ≤ szabo n := by
  obtain ⟨first,second,last⟩ := checks
  by_cases many : 2*M < (avoidRows F c).card
  · by_cases large : 3*M-2 < (avoidRows F c).card
    · have graph := CoverGraph.bounds w r hk high p hm
      exact ADWideGraph.finish w r hk charge graph.1 (ADWideGraph.saved w (graph.2 large).2) last
    have prices := at_size (by omega) hu
    rw [atSize,Bool.and_eq_true,Bool.and_eq_true] at prices
    have few : (triples F).card ≤ edgeLimit n := by
      have g := graph w r hk high
      by_contra! bad
      have ht : edgeLimit n + 1 ≤ (triples F).card := bad
      have quad := g.quadratic (crooked_covers w) p many (ht.trans (triples_le_edges w high g))
      rw [card_erase_of_mem w.point,card_board] at quad
      have test := prices.1.1
      unfold quadraticTest at test
      exact (of_decide_eq_true test).not_ge quad
    exact ADWideGraph.finish w r hk charge (le_of_not_gt large)
      (ADWideGraph.saved w few) second
  have root := PairRay.rooted w.good w.inside w.point w.misses
  exact ADWideGraph.finish w r hk charge (le_of_not_gt many) (J := 2*(n-1-W.card).choose 2)
    (by omega) first

def test (n h E M : ℕ) : Bool :=
  let j := pairCount (n-1-h)
  let l := pairCount (n-1)
  let top := 230*(n+(n-1)/4)
  decide (2*(E+115*(2*M)) < top + 15*(2*j)) &&
   (decide (2*(E+115*(3*M-2)) < top + 15*max (2*j) (l-edgeLimit n-exceptional n)) &&
    decide (2*(E+115*(4*M-4)) < top + 15*max (2*j) (l-h-exceptional n)))

theorem test_ok (pass : test n h E M = true) : Checks n h E M := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,pair_eq] at pass
  exact pass

private def entry (n base h : ℕ) : Bool :=
  test n h (base + ADFinal.total (ADWide.price n h) 18) (n-ADSharp.saving h)

private def row (n : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADPure.rate ((n-1)/d)) n
  scan (fun j => entry n base (28+j)) (2+n/2-28)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem block : scan (fun j => row (150+j)) 10 = true := by decide +kernel

theorem paid (hn : 150 ≤ n) (hu : n ≤ 159) (hm : 28 ≤ h) (cap : h ≤ 1+n/2) :
    Checks n h (ADWide.expense n h) (n-ADSharp.saving h) := by
  have pass := scan_block (f := row) (start := 150) (len := 10) block hn (by omega : n < 150+10)
  have hpass := scan_block
    (f := entry n (ADFinal.total (fun d => ADPure.rate ((n-1)/d)) n))
    (start := 28) (len := 2+n/2-28) (i := h) pass hm (by omega)
  simp only [entry,ADFinal.total_eq] at hpass
  exact test_ok hpass

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 150 ≤ n) (hu : n ≤ 159) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  by_contra! big
  have cap := HeightConclusion.height w big
  have hprice := ADSharp.cap w (by omega) hu
  have m : 2 ≤ n-ADSharp.saving W.card := by unfold ADSharp.saving; omega
  obtain ⟨B,ho,hq,reserve⟩ := outside w hn hu (by omega)
  have vis : ADWide.Visits F n c W.card := by
    intro d hd
    refine ⟨StarEarly.visit_fee w (by omega) hd,?_⟩
    intro pos
    have h := visit_limit w pos
    have cutoff : PairBlockers.limit n W.card < 19 := by
      rw [PairBlockers.limit,Nat.div_lt_iff_lt_mul (by omega : 0 < W.card-1)]
      omega
    omega
  have cost := ADWide.charge w hr (by omega) (by omega) ho hq reserve vis
  exact big.not_ge (priced_bound w r hk (by omega) (by omega) (by omega)
    cost hprice m (paid hn hu hm cap))

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 150 ≤ n) (hu : n ≤ 159) (hm : 28 ≤ W.card) :
    F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm
  have h' := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm)
  rwa [reflect_card] at h'

end
end Conjectures.Erdos272.Middle.ADSharpHigh
