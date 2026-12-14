module

public import Lean272.WitnessSplit
public import Lean272.GramClasses
public import Lean272.GramBound
public import Lean272.UniformIncidence
public import Lean272.SmallIncidence

/-! The full witness alternatives of Lemma lg:witness. The two avoiding
members B and Y determine h = B.card and k = Y.card respectively. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.WitnessLemma
open Finset WorstPoint WitnessSplit
open scoped Classical

variable {n k : ℕ} {F : Family} {c u : ℤ} {B Y : Block}

/-- The common rank estimate for both alternatives with extreme overlaps.
No hypothesis on the rows off the level is necessary. -/
theorem level_bound (inside : Inside n F) (hk : 4 ≤ k) (extreme : NoSplit F k) :
    (level F k).card ≤ n := by
  have hf : Inside n (level F k) := by
    intro S hs
    exact inside (mem_level.mp hs).1
  exact GramBound.card_le (k := k) hf (GramClasses.gram_entries hk extreme)

/-- All three bounds for the second alternative, including the floor
division in the strict case. -/
theorem single_bounds (w : Witness F n c B) (r : Second F c u Y)
    (hk : 4 ≤ Y.card) (single : Single F Y.card) :
    (level F Y.card).card ≤ n ∧
      (B.card = Y.card → (level F Y.card).card ≤ Y.card * (Y.card - 1) + 1) ∧
      (Y.card < B.card → (level F Y.card).card ≤ min B.card ((n - 1) / (Y.card - 1))) := by
  have extreme : NoSplit F Y.card :=
    fun S hs T ht hne => Or.inl (single.2 S hs T ht hne)
  exact ⟨level_bound w.inside hk extreme,
    fun eq => UniformIncidence.equal_minima w r eq single.2,
    fun lt => (SmallIncidence.strict_second w r lt single.2).2.2⟩

/-- Lemma lg:witness. The second alternative also retains an actual
distinct row meeting Y. The third alternative includes its own pair. -/
theorem witness (w : Witness F n c B) (r : Second F c u Y) (hk : 4 ≤ Y.card) :
    First F Y.card ∨
      (Single F Y.card ∧
        (∃ T ∈ level F Y.card, Y ≠ T ∧ (Y ∩ T).card = 1) ∧
        (level F Y.card).card ≤ n ∧
        (B.card = Y.card → (level F Y.card).card ≤ Y.card * (Y.card - 1) + 1) ∧
        (Y.card < B.card → (level F Y.card).card ≤ min B.card ((n - 1) / (Y.card - 1)))) ∨
      (Clustered F Y.card ∧ (level F Y.card).card ≤ n) := by
  rcases WitnessSplit.alternatives w r with first | ⟨single, pair⟩ | clustered
  · exact Or.inl first
  · exact Or.inr (Or.inl ⟨single, pair, single_bounds w r hk single⟩)
  · exact Or.inr (Or.inr ⟨clustered, level_bound w.inside hk clustered.2.1⟩)

end Conjectures.Erdos272.Middle.WitnessLemma
