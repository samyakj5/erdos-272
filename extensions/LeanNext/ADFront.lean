module

public import LeanNext.ADSeries
public import LeanNext.ADExtended

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two and
eq:pairs-budget. Use the same horizon for the mixed visitor charges
and the outside reserve. Only the graph estimate needs n ≥ 92. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADFront
open Finset WorstPoint ReserveGrid PairAggregate StarNegative CoverGraph UnequalHigh
open ADSeries (Occupied outside)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n d i g z M E k a b : ℕ} {c u : ℤ} {B : Finset ℕ}

def mixed (F : Family) (c : ℤ) (g : ℕ) :=
  (Icc 1 g).filter fun d => Aligned F c d ∧ 0 < countAt F c d

theorem mem_mixed : d ∈ mixed F c g ↔ 1 ≤ d ∧ d ≤ g ∧ Occupied F c d := by
  simp only [mixed,mem_filter,mem_Icc,Occupied]
  tauto

theorem split_early (F : Family) (c : ℤ) (g : ℕ) :
    (∑ i ∈ mixed F c g, countAt F c i) + (∑ i ∈ outside F c g, countAt F c i) =
      ∑ i ∈ Icc 1 g, countAt F c i := by
  let A := (Icc 1 g).filter fun i => 0 < countAt F c i
  have ha : mixed F c g = A.filter (Aligned F c) := by
    ext i
    simp only [mixed,A,mem_filter]
    tauto
  have hb : outside F c g = A.filter fun i => ¬ Aligned F c i := by
    ext i
    simp only [outside,A,mem_filter]
    tauto
  rw [ha,hb,sum_filter_add_sum_filter_not]
  apply sum_subset (filter_subset ..)
  intro i hi hn
  by_contra h
  exact hn (mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero h⟩)

theorem mixed_live (w : Witness F n c W) (room : g ≤ n) (ho : Witnessed F c B) :
    mixed F c g ⊆ live n B := by
  intro i hi
  obtain ⟨lo,top,al,hp⟩ := mem_mixed.mp hi
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,top.trans room⟩,?_⟩
  intro hb
  obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (visitors F c i).card from hp)
  have hv := (mem_avoids.mp hs).1
  exact (PairBlockers.blocked_row w.good ho hb hv).1 (al S hv)

def Slot (Q : ℕ → ℕ) (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (g d a : ℕ) : Prop :=
  ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
    115*(roots F c d).card + 115*(if d ∈ mixed F c g then countAt F c d else 0) +
      100*(PairCells.assigned F c B d R).card ≤ 100*R.card + Q ((n-1)/d) + a

theorem lift_slot {Q : ℕ → ℕ} (hg : 6 ≤ g) (hd : d ≤ 6)
    (price : ADMultiCharge.SlotAt Q F n c B d a) : Slot Q F n c B g d a := by
  have eq : d ∈ mixed F c g ↔ d ∈ StarEarly.active F c := by
    simp only [mixed,StarEarly.active,mem_filter,mem_Icc,hd,hd.trans hg]
  unfold Slot
  simp only [eq]
  exact price

set_option maxHeartbeats 1200000 in
theorem aggregateIndexed (Q : ℕ → ℕ → ℕ) (w : Witness F n c W) (room : g ≤ n)
    (P : ℕ → ℕ) (ho : Witnessed F c B) (hq : quota n c B = 0)
    (reserve : 115*(∑ i ∈ outside F c g, countAt F c i) ≤ 100*(blockPool n c B).card + 5*z)
    (pick : ∀ d : ℕ, 0 < d → Slot (Q d) F n c B g d
      (if d ∈ mixed F c g then P d else 0))
    (tail : ∀ i, g < i → 115*countAt F c i ≤ P i) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + ((∑ i ∈ Icc 1 n, Q i ((n-1)/i)) + (∑ i ∈ Icc 1 n, P i) + 5*z) := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      115*(roots F c d).card + 115*(if d ∈ mixed F c g then countAt F c d else 0) +
          100*(PairCells.assigned F c B d R).card ≤
        100*R.card + Q d ((n-1)/d) + (if d ∈ mixed F c g then P d else 0) := by
    by_cases hd : d ∈ live n B
    · obtain ⟨R,hR⟩ := pick d (mem_Icc.mp (mem_filter.mp hd).1).1
      exact ⟨R,fun _ => hR⟩
    exact ⟨∅,fun h => (hd h).elim⟩
  choose K h using one
  have hk : Legal n c B K := ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2.1⟩
  have sub := mixed_live w room ho
  have sums := sum_le_sum (s := live n B) fun i hi => (h i hi).2.2
  simp only [sum_add_distrib,← mul_sum] at sums
  rw [ADLowCharge.selected_sum sub (countAt F c),ADLowCharge.selected_sum sub P] at sums
  have roots_eq : (∑ i ∈ live n B, (roots F c i).card) = ∑ i ∈ Icc 1 n, (roots F c i).card := by
    apply sum_subset (filter_subset ..)
    intro i hi absent
    have block : Blocked B i := by
      by_contra hbad
      exact absent (mem_filter.mpr ⟨hi,hbad⟩)
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨S,hS⟩
    obtain ⟨ht,hc⟩ := mem_through.mp hS
    exact (PairBlockers.blocked_row w.good ho block ht).2 hc
  rw [roots_eq] at sums
  have pure : (∑ i ∈ live n B, Q i ((n-1)/i)) ≤
      ∑ i ∈ Icc 1 n, Q i ((n-1)/i) := sum_le_sum_of_subset (filter_subset ..)
  have ledger := global_count w.good w.inside w.point ho hk
  rw [hq,source] at ledger
  have steps := steps_count w.inside
  simp_rw [← visitors_roots F c,sum_add_distrib] at steps
  have all (d : ℕ) (_hd : d ∈ Icc 1 n) :
      115*countAt F c d + (if d ∈ mixed F c g then P d else 0) ≤
        115*(if d ≤ g then countAt F c d else 0) + P d := by
    by_cases hd : d ≤ g
    · rw [ite_eq_left hd]
      split <;> omega
    have inactive : d ∉ mixed F c g := fun ha =>
      hd (mem_Icc.mp (mem_filter.mp ha).1).2
    rw [ite_eq_right inactive,ite_eq_right hd]
    have := tail d (by omega)
    omega
  have incl : mixed F c g ⊆ Icc 1 n := sub.trans (filter_subset ..)
  have six : (Icc 1 n).filter (fun i => i ≤ g) = Icc 1 g := by
    ext i
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  have later := sum_le_sum all
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr incl,← sum_filter,six] at later
  have split := split_early F c g
  unfold countAt at sums later split reserve
  omega

theorem priced_bound (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 92 ≤ n) (hu : n ≤ 299) (high : 3 < W.card)
    (charge : 100*(crooked (through F c)).card + 115*(regular F).card ≤ 100*(n-1).choose 2+E)
    (p : Price ((board n).erase c) (avoidRows F c) M) (hm : 2 ≤ M)
    (checks : ADSharpHigh.Checks n W.card E M) : F.card ≤ szabo n := by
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

theorem width (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 6 ≤ n) (hm : 5 ≤ W.card)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (low : 3 ≤ k) (high : k ≤ W.card) (pass : ADWidth.test n W.card k a b = true) :
    F.card ≤ szabo n := by
  simp only [ADWidth.test,decide_eq_true_eq,UnequalHigh.pair_eq] at pass
  have reg := ADExtended.regular_width w hr ha hb low high
  have avoid := (CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w hm) (by omega)).1
  have roots := PairRay.rooted w.good w.inside w.point w.misses
  have partn := UnequalHigh.partition w r hk
  have decomp := base_decomp w.point
  rw [links_card w.point,card_board] at decomp
  unfold szabo
  omega

end
end Conjectures.Erdos272.Middle.ADFront
