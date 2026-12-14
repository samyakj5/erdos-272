module

public import LeanNext.StarUniform
public import LeanNext.ADMidConclusion

/-!
The upper range in paper/tex/large.tex, after Propositions prop:pairs-pre,
prop:pairs-equal and prop:pairs-long. The only remaining hypothesis
for these boards concerns the assigned tests for second minimum at
least four. No excluded small-board test or pair bound is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UpperOnly
open Finset WorstPoint MiddlePartition CoverGraph
open scoped Classical BigOperators

variable {n : ℕ}

/-- Impose a test only at the key selected for this alternative. -/
def AssignedTests (n : ℕ) : Prop :=
  ∀ {F : Family} {a i : ℕ} {u : ℤ} {B Y : Block}, MiddlePartition.Frame n F a i u B Y →
    UpperIndex.Domain n Y.card B.card → ∀ j, 1 ≤ j → j ≤ 3 →
    MiddlePartition.Alternative F Y j → Incidence n F B Y j →
    ∀ key, UpperIndex.Assigned n Y.card B.card j key → F.card ≤ szabo n

theorem larger (hn : 150 ≤ n) (tests : AssignedTests n) :
    MiddleBridge.Larger n := by
  intro F a i u B Y d hk j jl ju alt inc
  have dom : UpperIndex.Domain n Y.card B.card := ⟨hn,d.hi,hk,d.ordered,d.hUpper⟩
  obtain ⟨key, assigned, _⟩ := UpperIndex.unique_assignment dom jl ju
  have h := tests d dom j jl ju alt inc key assigned
  exact ⟨fun _ _ _ => h, fun _ _ _ _ _ _ _ => h, fun _ _ => h,
    fun _ _ _ _ _ _ => h, fun low => by omega, fun _ low => by omega,
    fun low => by omega, fun _ low => by omega, fun _ low => by omega⟩

theorem indexed (lo : 176 ≤ n) (hi : n ≤ 299) (tests : AssignedTests n) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) :=
  MiddleBridge.indexed (by omega) hi (StarUniform.pairCase lo hi)
    (ADMidConclusion.triples (by omega) hi) (larger (by omega) tests)

end Conjectures.Erdos272.Middle.UpperOnly
