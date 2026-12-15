module

public import LeanNext.FixedBridgeRange
public import LeanNext.ADHundred
public import LeanNext.StarForty
public import LeanNext.SmallHeightExtra
public import LeanNext.LargeHeightFastAll

/-!
For boards 100 to 299 the two small second minima are settled.
The displayed finite region isolates the remaining obligations at four
and above. Its points are index entries. Realizability of an index
requires all the hypotheses in `Tests`.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HundredReduction
open Finset WorstPoint MiddlePartition CoverGraph
open LargeHeightShortTable (floorHeight threshold)
open scoped Classical BigOperators

variable {n a i : ℕ} {F : Family} {B Y : Block} {u : ℤ}

/-- The first two comparisons remove the low and high tails. -/
structure Remaining (n k h : ℕ) : Prop where
  low : 4 ≤ k
  ordered : k ≤ h
  small : 150 ≤ n → k ≤ 6 → h ≤ 15 → n < SmallHeight.nextBoard k h
  high : floorHeight n ≤ h → k < threshold n h
  last : 294 ≤ n → h ≤ 15 → 7 ≤ k
  fixed : k < FixedBridgeRange.threshold n

theorem necessary (d : MiddlePartition.Frame n F a i u B Y) (lo : 100 ≤ n) (low : 4 ≤ Y.card)
    (bad : szabo n < F.card) : Remaining n Y.card B.card := by
  refine ⟨low,d.ordered,?_,?_,?_,?_⟩
  · intro hn hk hh
    exact lt_of_not_ge fun h => bad.not_ge
      (SmallHeight.expanded d.first d.second d.ordered low hk hh hn d.hi h)
  · intro hh
    exact lt_of_not_ge fun h => bad.not_ge
      (LargeHeightFastAll.bound d.first d.second lo d.hi hh h d.hUpper)
  · intro hn hh
    by_contra! small
    exact bad.not_ge (SmallHeight.upper_six_boards d.first d.second d.ordered
      low (by omega) hh hn d.hi)
  · exact lt_of_not_ge fun h => bad.not_ge
      (FixedBridgeRange.bound d.first d.second lo d.hi h)

set_option maxHeartbeats 3500000 in
theorem sizes {k h : ℕ} (r : Remaining n k h) :
    h ≤ 41 ∧ k ≤ 18 ∧ (275 ≤ n → h ≤ 29) := by
  have floor : floorHeight n ≤ 22 := by
    unfold floorHeight
    split_ifs <;> omega
  constructor
  · by_contra! big
    apply (r.high (by omega)).not_ge
    apply le_trans _ r.low
    simp only [threshold, ite_eq_left (show 38 ≤ h by omega),
      ite_eq_left (show 42 ≤ h by omega),
      ite_eq_left (show 39 ≤ h by omega),
      ite_eq_left (show 34 ≤ h by omega),
      ite_eq_left (show 32 ≤ h by omega),
      ite_eq_left (show 31 ≤ h by omega),
      ite_eq_left (show 30 ≤ h by omega), ite_self, max_self, le_refl]
  constructor
  · have hk := r.fixed
    unfold FixedBridgeRange.threshold at hk
    split_ifs at hk <;> omega
  intro hn
  by_contra! big
  apply (r.high (by omega)).not_ge
  apply le_trans _ r.low
  simp only [threshold, ite_eq_right (show ¬n < 114 by omega),
    ite_eq_right (show ¬n < 140 by omega),
    ite_eq_right (show ¬n < 160 by omega),
    ite_eq_right (show ¬n < 175 by omega),
    ite_eq_right (show ¬n < 200 by omega),
    ite_eq_right (show ¬n < 225 by omega),
    ite_eq_right (show ¬n < 250 by omega),
    ite_eq_right (show ¬n < 275 by omega),
    ite_eq_left (show 30 ≤ h by omega), max_self, le_refl]

/-- The remaining tests keep the hypotheses of the oriented reduction. -/
def Tests (n : ℕ) : Prop :=
  ∀ {G : Family} {b p : ℕ} {v : ℤ} {D Z : Block}, MiddlePartition.Frame n G b p v D Z →
    Remaining n Z.card D.card → ∀ j, 1 ≤ j → j ≤ 3 →
    Alternative G Z j → Incidence n G D Z j →
      MainTests n G ((b : ℤ) + 1) v D Z j

theorem larger (lo : 100 ≤ n) (tests : Tests n) : MiddleBridge.Larger n := by
  intro G b p v D Z d low j jl ju alt inc
  by_cases bad : szabo n < G.card
  · exact tests d (necessary d lo low bad) j jl ju alt inc
  have h := le_of_not_gt bad
  exact ⟨fun _ _ _ => h, fun _ _ _ _ _ _ _ => h, fun _ _ => h,
    fun _ _ _ _ _ _ => h, fun low => by omega, fun _ low => by omega,
    fun low => by omega, fun _ low => by omega, fun _ _ _ _ _ => h⟩

theorem indexed (lo : 100 ≤ n) (hi : n ≤ 299) (tests : Tests n) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) :=
  MiddleBridge.indexed (by omega) hi (StarForty.pairs (by omega) hi)
    (ADHundred.triples lo hi) (larger lo tests)

end Conjectures.Erdos272.Middle.HundredReduction
