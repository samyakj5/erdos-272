module

public import Conjectures.Erdos272.ReduceSecond

/-!
The two containment hypotheses of portico.tex. The comparison tables are
separate arithmetic obligations. Here we recover their precise input domains,
including inheritance from a smaller threshold on the same board.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.Portico
open Finset WorstPoint

variable {n H : ℕ} {c d : ℤ} {F : Family} {B Y : Block}

def below (F : Family) (H : ℕ) : Family := F.filter (fun S => S.card < H)

def fives (F : Family) : Family := F.filter (fun S => S.card = 5)

def OneOrFour (F : Family) : Prop :=
  ∀ S ∈ fives F, ∀ T ∈ fives F, S ≠ T →
    (S ∩ T).card = 1 ∨ (S ∩ T).card = 4

/-- In particular the containment test at the first point cannot be
increased by one without losing the avoiding member itself. -/
theorem root_iff (w : Witness F n c B) :
    Star (below F H) c ↔ H ≤ B.card := by
  constructor
  · intro hc
    obtain ⟨hB, miss⟩ := mem_avoids.mp w.misses
    exact Nat.le_of_not_gt (fun lt => miss (hc (mem_filter.mpr ⟨hB, lt⟩)))
  intro bound S hs
  obtain ⟨hS, small⟩ := mem_filter.mp hs
  by_contra miss
  exact small.not_ge (bound.trans (w.lower S (mem_avoids.mpr ⟨hS, miss⟩)))

/-- No ordering hypothesis on the two cardinalities is needed. -/
theorem pair_iff (w : Witness F n c B) (r : Second F c d Y) :
    (Star (below F H) c ∧ Star (below F H) d) ↔ H ≤ Y.card := by
  constructor
  · intro a
    obtain ⟨hY, miss⟩ := mem_avoids.mp r.misses
    exact Nat.le_of_not_gt (fun lt => miss (a.2 (mem_filter.mpr ⟨hY, lt⟩)))
  intro bound
  obtain ⟨T, hT, misses, small⟩ := w.others d
  refine ⟨(root_iff w).mpr (bound.trans
    ((r.lower T (mem_avoids.mpr ⟨hT, misses⟩)).trans small)), ?_⟩
  intro S hs
  obtain ⟨hS, lt⟩ := mem_filter.mp hs
  by_contra miss
  exact lt.not_ge (bound.trans (r.lower S (mem_avoids.mpr ⟨hS, miss⟩)))

/-- The off-board possibility allowed by Second causes no extra assumption.
If there are no short members we may pick a point of B distinct from c. -/
structure Hyp (n : ℕ) (F : Family) (c : ℤ) (H : ℕ) : Prop where
  good : Good F
  inside : Inside n F
  point : c ∈ board n
  root : Star (below F H) c
  pair : ∃ u ∈ board n, c ≠ u ∧ Star (below F 5) c ∧ Star (below F 5) u

theorem hypotheses_iff (w : Witness F n c B) (r : Second F c d Y)
    (hk : 5 ≤ Y.card) : Hyp n F c H ↔ H ≤ B.card := by
  refine ⟨fun a => (root_iff w).mp a.root, fun h => ?_⟩
  obtain ⟨hc, hd⟩ := (pair_iff w r).mpr hk
  refine ⟨w.good, w.inside, w.point, (root_iff w).mpr h, ?_⟩
  by_cases he : (below F 5).Nonempty
  · obtain ⟨S, hs⟩ := he
    exact ⟨d, w.inside (mem_filter.mp hs).1 (hd hs), r.diff, hc, hd⟩
  obtain ⟨hB, miss⟩ := mem_avoids.mp w.misses
  obtain ⟨u, hu⟩ := w.good.ne w.many hB
  exact ⟨u, w.inside hB hu, fun eq => miss (eq.symm ▸ hu), hc,
    fun S hs => False.elim (he ⟨S, hs⟩)⟩

/-- The same anchors give the sharp fixed-pair cap on the crooked part
of the short reserve. Regular short members are excluded from this cap. -/
theorem short_crooked (a : Hyp n F c H) (hn : 2 ≤ n) :
    (crooked (below F 5)).card + 2 ≤ n := by
  obtain ⟨u, _, diff, hc, hu⟩ := a.pair
  have sub : crooked (below F 5) ⊆ F := by
    intro S hs
    exact (mem_filter.mp (mem_crooked.mp hs).1).1
  by_cases ne : (crooked (below F 5)).Nonempty
  · exact PairRay.fixed_pair (a.good.sub sub) (a.inside.sub sub)
      (fun _ hs => hc (mem_crooked.mp hs).1) (fun _ hs => hu (mem_crooked.mp hs).1)
      diff (fun _ hs => (mem_crooked.mp hs).2) ne
  rw [not_nonempty_iff_eq_empty.mp ne, card_empty, zero_add]
  exact hn

/-- Actual ALL comparison rows on 22..59. -/
def ALL (n H : ℕ) : Prop :=
  (22 ≤ n ∧ n ≤ 24 ∧ H = 6) ∨ (25 ≤ n ∧ n ≤ 33 ∧ H = 7) ∨
  (34 ≤ n ∧ n ≤ 42 ∧ H = 8) ∨ (43 ≤ n ∧ n ≤ 52 ∧ H = 9) ∨
  (53 ≤ n ∧ n ≤ 59 ∧ H = 10)

/-- Actual MIN5 comparison rows, including overlaps with ALL. -/
def MIN5 (n H : ℕ) : Prop :=
  (25 ≤ n ∧ n ≤ 27 ∧ H = 6) ∨ (32 ≤ n ∧ n ≤ 35 ∧ H = 7) ∨
  (40 ≤ n ∧ n ≤ 44 ∧ H = 8) ∨ (49 ≤ n ∧ n ≤ 54 ∧ H = 9) ∨
  (n = 59 ∧ H = 10)

def allCut (n : ℕ) : ℕ :=
  if n ≤ 24 then 6 else if n ≤ 33 then 7 else if n ≤ 42 then 8
  else if n ≤ 52 then 9 else 10

def minCut (n : ℕ) : ℕ :=
  if n ≤ 27 then 6 else if n ≤ 35 then 7 else if n ≤ 44 then 8
  else if n ≤ 54 then 9 else 10

theorem all_row (lo : 22 ≤ n) (hi : n ≤ 59) : ALL n (allCut n) := by
  unfold ALL allCut
  split_ifs <;> omega

theorem min_row (lo : 22 ≤ n) (hi : n ≤ 59) :
    ALL n (minCut n) ∨ MIN5 n (minCut n) := by
  unfold ALL MIN5 minCut
  split_ifs <;> omega

theorem empty_below_iff :
    (below F H).card = 0 ↔ ∀ S ∈ F, H ≤ S.card := by
  rw [card_eq_zero]
  constructor
  · intro hz S hs
    apply Nat.le_of_not_gt
    intro lt
    have hm : S ∈ below F H := mem_filter.mpr ⟨hs, lt⟩
    rw [hz] at hm
    exact notMem_empty S hm
  intro a
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨S, hs⟩
  obtain ⟨hS, lt⟩ := mem_filter.mp hs
  exact lt.not_ge (a S hS)

/-- The ALL call is available precisely from the stated threshold onward. -/
theorem unrestricted (w : Witness F n c B) (r : Second F c d Y)
    (hk : 5 ≤ Y.card) (lo : 22 ≤ n) (hi : n ≤ 59) :
    (∃ H, ALL n H ∧ Hyp n F c H) ↔ allCut n ≤ B.card := by
  constructor
  · rintro ⟨H, row, data⟩
    have bound := (hypotheses_iff w r hk).mp data
    unfold ALL at row
    unfold allCut
    split_ifs <;> omega
  exact fun bound => ⟨allCut n, all_row lo hi, (hypotheses_iff w r hk).mpr bound⟩

/-- At minimum at least five one may take the better of the two tables.
The absence of shorter members is tested on the family itself. -/
theorem restricted (w : Witness F n c B) (r : Second F c d Y)
    (hk : 5 ≤ Y.card) (lo : 22 ≤ n) (hi : n ≤ 59) :
    (∃ H, (ALL n H ∨ MIN5 n H) ∧ Hyp n F c H ∧ (below F 5).card = 0) ↔
      minCut n ≤ B.card ∧ ∀ S ∈ F, 5 ≤ S.card := by
  constructor
  · rintro ⟨H, row, data, empty⟩
    refine ⟨?_, empty_below_iff.mp empty⟩
    have bound := (hypotheses_iff w r hk).mp data
    unfold ALL MIN5 at row
    unfold minCut
    split_ifs <;> omega
  rintro ⟨bound, size⟩
  exact ⟨minCut n, min_row lo hi, (hypotheses_iff w r hk).mpr bound,
    empty_below_iff.mpr size⟩

/-- The five-member reserve is empty at minimum at least six. Thus the
extra pairwise restriction of Penthouse holds independently of six-set splits. -/
theorem penthouse_six (w : Witness F n c B) (height : H ≤ B.card)
    (size : ∀ S ∈ F, 6 ≤ S.card) :
    Star (below F H) c ∧ (below F 5).card = 0 ∧
      (fives F).card = 0 ∧ OneOrFour F := by
  have absent (S : Block) (hs : S ∈ fives F) : False := by
    obtain ⟨hS, eq⟩ := mem_filter.mp hs
    have bound := size S hS
    omega
  refine ⟨(root_iff w).mpr height, empty_below_iff.mpr (fun S hs =>
    Nat.le_trans (by decide : 5 ≤ 6) (size S hs)), ?_, ?_⟩
  · rw [card_eq_zero]
    exact not_nonempty_iff_eq_empty.mp (fun ⟨S, hs⟩ => absent S hs)
  intro S hs
  exact (absent S hs).elim

end Conjectures.Erdos272.Middle.Portico
