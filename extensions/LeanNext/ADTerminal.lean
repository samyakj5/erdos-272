module

public import LeanNext.ADTree
public import LeanNext.ADClipWeight
public import LeanNext.ADNineShort
public import LeanNext.HeightConclusion
public import LeanNext.ADParityFees

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, Lemma lem:pairs-graph,
and Proposition prop:pairs-equal. The transfer estimate only needs five
common-anchor prices. Use the sharper short-cell table at two steps
in the ten exceptional cases, with all other steps unchanged. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADTerminal
open Finset WorstPoint ReserveGrid CoverGraph
open ADDepthCharge (Can)
open ADParityChecks (special four five)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h g k : ℕ} {c u : ℤ}

def price (n h : ℕ) :=
  if 18 ≤ h then n-(h-(27-h)) else
  if 15 ≤ h then n-8 else if 14 ≤ h then n-6 else if 12 ≤ h then n-5 else n-4

theorem price_ok (w : Witness F n c W) (hu : n ≤ 99) (hm : 5 ≤ W.card) :
    Price ((board n).erase c) (avoidRows F c) (price n W.card) := by
  unfold price
  split
  · exact ADClip99.cap w (by omega) hu
  split
  · exact ADClipWeight.eight w (by omega) hu
  split
  · exact ADClipWeight.six w (by omega) hu
  split
  · exact ADClipWeight.five w (by omega) hu
  exact CoreDivisors.price_lt w hm

def leaf (n h g k : ℕ) := decide (n = 94 ∧ special h g k)

def refineCost (C : ℕ → ℕ) (h d : ℕ) :=
  if d = 4 then four h else if d = 5 then five h else C d

def row (C : ℕ → ℕ → ℕ → ℕ) (n h : ℕ) :=
  ADTree.row (C n h) (leaf n h) n h (price n h)

def band (C : ℕ → ℕ → ℕ → ℕ) (n low len : ℕ) := scan (fun j => row C n (low+j)) len

def remaining (C : ℕ → ℕ → ℕ → ℕ) (h g k : ℕ) :=
  ADDepthCharge.test (refineCost (C 94 h) h) g k 94 h (price 94 h)

structure Passed (C : ℕ → ℕ → ℕ → ℕ) : Prop where
  general : ∀ {n h}, 94 ≤ n → n ≤ 99 → 6 ≤ h → h ≤ 1+n/2 → row C n h = true
  last : ∀ {h g k}, special h g k → remaining C h g k = true

variable {C : ℕ → ℕ → ℕ → ℕ}

theorem band_ok {low len : ℕ} (ok : band C n low len = true)
    (hl : low ≤ h) (hu : h < low+len) : row C n h = true :=
  scan_block (f := row C n) ok hl hu

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 94 ≤ n) (hu : n ≤ 99) (hm : 6 ≤ W.card)
    (can : ∀ g, 6 ≤ g → g ≤ 10 → Can F n c g (C n W.card))
    (specialCan : ∀ g k, 6 ≤ g → g ≤ 10 → ADDepth.Valid F c g k → special W.card g k →
      n = 94 → Can F n c g (refineCost (C n W.card) W.card))
    (ok : Passed C) : F.card ≤ szabo n := by
  by_contra! big
  have top := HeightConclusion.height w big
  have p := price_ok w hu (by omega)
  have enough : 2 ≤ price n W.card := by unfold price; split_ifs <;> omega
  have test := ok.general hn hu hm top
  unfold row at test
  refine big.not_ge (ADTree.of_row w hr r hk (by omega) (by omega) (by omega)
    p enough can ?_ test)
  intro g k lo hi v spec
  rw [leaf,decide_eq_true_eq] at spec
  obtain ⟨eq,hit⟩ := spec
  have final := ok.last hit
  refine ADDepthCharge.from_test w hr r hk (by omega) (by omega) (by omega) (by omega)
    v (specialCan g k lo hi v hit eq) p enough ?_
  rw [eq]
  exact final

theorem low (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 94 ≤ n) (hu : n ≤ 99) (hm : W.card ≤ 5) : F.card ≤ szabo n := by
  obtain ⟨S,hs,hmiss,hcard⟩ := w.others u
  have := r.lower S (mem_avoids.mpr ⟨hs,hmiss⟩)
  by_cases eq : W.card = 3
  · exact TripleEnd.equal_three w r eq hk hn (by omega)
  by_cases four : W.card = 4
  · exact UnequalEnd.height_four w r hk four (by omega) (by omega)
  exact ADNineShort.five w r hk hn hu (by omega)

end
end Conjectures.Erdos272.Middle.ADTerminal
