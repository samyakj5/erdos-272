module

public import Lean272.MiddlePartition
public import LeanNext.HeightConclusion
public import LeanNext.UnequalHigh

/-!
paper/tex/pairs.tex, Propositions pairs-pre, pairs-equal and pairs-long.
Reduce the indexed middle-board theorem to the second minimum two,
residual triples and the existing tests at second minimum at least four.
The height assertion of Preliminary and the checked triple ranges are
proved here from their individual modules.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.MiddleBridge
open Finset WorstPoint MiddlePartition CoverGraph
open scoped Classical BigOperators

variable {n a i : ℕ} {F : Family} {c u : ℤ} {B Y : Block}

/-- Only the second-minimum-two case remains in pairs-pre. Both marked
points are on the board, and the height cap is already available. -/
def PairCase (n : ℕ) : Prop :=
  ∀ {G : Family} {x v : ℤ} {D Z : Block},
    Witness G n x D → Second G x v Z → v ∈ board n →
    Z.card = 2 → D.card ≤ 1 + n/2 → G.card ≤ szabo n

theorem preliminary (lo : 22 ≤ n) (pairs : PairCase n) : Preliminary n := by
  intro G x D w big
  have cap := HeightConclusion.height w big
  obtain ⟨v,hv,Z,r,hl,_⟩ := MiddleGoal.second_on_board w (by omega)
  refine ⟨(TwoPairs.three_le_second_iff w r).mp ?_,cap⟩
  by_contra! low
  exact big.not_ge (pairs w r hv (by omega) cap)

/-- The first weighted count must leave room for a whole additional
row. Here U counts crooked avoiders and V counts regular avoiders. -/
def FirstOpen (n h U V : ℕ) : Prop :=
  21 * (n + (n-1)/4 + 1) + (n-1-h).choose 2 ≤ 21 * (1 + U + V) + 11*n

/-- Retain the actual number of singles, the actual triple counts and
the entire deduction for rooted rows with more than two unpaid pairs. -/
def SecondOpen (n : ℕ) (F : Family) (c : ℤ) : Prop :=
  40 * (n + (n-1)/4 + 1) + 20 * (n-1).choose 2 +
    20 * (∑ S ∈ crooked (through F c), ((ProtectedPairs.unpaid c S).card - 2)) ≤
    40 * (1 + (avoidRows F c).card) + 19 * UnequalEnd.cost n +
    20 * ((triples F).card + (ProtectedPairs.singles F c).card) +
    19 * (smallProgressions F 4).card + 11*n + 21 * (avoids (regular F) c).card

/-- Necessary numerical and geometric conditions for an open unequal
triple. The centre c is one-based. No bound on the size of F is an input.
The two weighted comparisons apply even on boards below 92. -/
structure Gap (n h : ℕ) (F : Family) (c : ℤ) : Prop where
  above : 92 ≤ n → 4 + (n-92)/12 < h
  unweighted : n + (n-1)/4 + (n-1-h).choose 2 <
    1 + (avoidRows F c).card + (regular F).card
  first : FirstOpen n h (avoidRows F c).card (avoids (regular F) c).card
  second : SecondOpen n F c
  direct : 2*h + 5 ≤ n → n + (n-1)/4 + (n-1-h).choose 2 <
    1 + min (TripleEnd.apCost n) (UnequalEnd.cost n + h) + (4*(n-3)-4)
  matching : 92 ≤ n → UnequalHigh.middleBound n < (avoidRows F c).card →
    UnequalHigh.lastRoom n < (avoids (regular F) c).card
  middle : 125 ≤ n → UnequalHigh.lowBound n < (avoidRows F c).card →
    (avoidRows F c).card ≤ UnequalHigh.middleBound n →
    UnequalHigh.middleRoom n < (avoids (regular F) c).card
  regularTest : 125 ≤ n → h ≤ UnequalHigh.heightLimit n →
    UnequalHigh.allowance n h < (avoids (regular F) c).card
  ordinary : 220 ≤ n → 47*n ≤ 100*h →
    UnequalHigh.reserve n < (avoids (WorstPoint.ordinary F) c).card
  offCenter : 260 ≤ n → 47*n ≤ 100*h →
    ((n/2+2 : ℕ) : ℤ) < c-1 ∨ ((n/2+2 : ℕ) : ℤ) < (n:ℤ)-c

theorem Gap.reserve (g : Gap n B.card F c) (cap : B.card ≤ 1 + n/2) (hn : 220 ≤ n) :
    UnequalHigh.reserve n < (avoids (regular F) c).card := by
  apply lt_of_le_of_lt (UnequalHigh.reserve_le n B.card)
  exact g.regularTest (by omega) (by rw [UnequalHigh.heightLimit,ite_eq_left hn]; omega)

/-- All exclusions use the actual family and the same two witnesses. -/
theorem gap_of_excess (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hh : 4 ≤ B.card) (hi : n ≤ 299)
    (big : szabo n < F.card) : Gap n B.card F c := by
  have cap : B.card ≤ n/2 + 1 := by have := HeightConclusion.height w big; omega
  have above (hn : 92 ≤ n) : 4 + (n-92)/12 < B.card := by
    by_contra! low
    exact big.not_ge (UnequalEnd.unequal_three w r hk (by omega) low hn hi)
  have high (hn : 92 ≤ n) : 5 ≤ B.card := by have := above hn; omega
  have he := base_decomp w.point
  rw [links_card w.point,card_board] at he
  have excess : (n-1).choose 2 + n + (n-1)/4 + 1 ≤ F.card := by
    unfold szabo at big
    omega
  refine ⟨above,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have ha := UnequalHigh.partition w r hk
    have hb := PairRay.rooted w.good w.inside w.point w.misses
    omega
  · have h := UnequalHigh.first_charge w r hk
    unfold FirstOpen
    omega
  · have h := UnequalHigh.second_charge w r hk
    unfold SecondOpen
    omega
  · intro room
    have h := UnequalEnd.family_price w r hk (by omega) room le_rfl
    omega
  · intro hn large
    by_contra! small
    exact big.not_ge (UnequalHigh.matching_case w r hk (high hn) cap hn hi large small)
  · intro hn large small
    by_contra! hv
    exact big.not_ge (UnequalHigh.middle_case w r hk (high (by omega)) hn hi large small hv)
  · intro hn lim
    by_contra! hv
    exact big.not_ge (UnequalHigh.bounded_away w r hk (high (by omega)) cap hn hi lim hv)
  · intro hn tall
    by_contra! few
    exact big.not_ge (UnequalHigh.few_ordinary w r hk tall cap hn hi few)
  · intro hn tall
    by_contra! center
    exact big.not_ge (UnequalHigh.central w r hk tall cap hn hi center.1 center.2)

/-- The only triple checks left. Neither clause is required at k ≥ 4.
For the equal branch the actual regular count must exceed the amount
left after the unconditional bound on all other rows. -/
structure TripleTests (n : ℕ) (F : Family) (a i : ℕ) (B : Block) : Prop where
  equal : B.card = 3 → n ≤ 93 → szabo n < (regular F).card + (7*n-25) →
    F.card ≤ szabo n
  unequal : 4 ≤ B.card → a ≤ i → Gap n B.card F ((a:ℤ)+1) → F.card ≤ szabo n

theorem equal_bound (d : MiddlePartition.Frame n F a i u B Y) (hk : Y.card = 3)
    (hh : B.card = 3) (t : TripleTests n F a i B) : F.card ≤ szabo n := by
  by_cases hn : 94 ≤ n
  · exact TripleEnd.equal_three d.first d.second hh hk hn d.hi
  have h := TripleCore.equal_three_price d.first d.second hh hk (by have := d.lo; omega)
  have hsplit := split_regular F
  by_cases htest : szabo n < (regular F).card + (7*n-25)
  · exact t.equal hh (by omega) htest
  omega

theorem unequal_bound (d : MiddlePartition.Frame n F a i u B Y) (hk : Y.card = 3)
    (hh : 4 ≤ B.card) (t : TripleTests n F a i B) : F.card ≤ szabo n := by
  have hor : a ≤ i := by simpa [Oriented,hk] using d.orient
  by_contra! big
  exact big.not_ge (t.unequal hh hor (gap_of_excess d.first d.second hk hh d.hi big))

/-- The original provider interface for second minimum at least four,
unchanged down to the selected alternative and its incidence bounds. -/
def Larger (n : ℕ) : Prop :=
  ∀ {G : Family} {b p : ℕ} {v : ℤ} {D Z : Block}, MiddlePartition.Frame n G b p v D Z →
    4 ≤ Z.card → ∀ j, 1 ≤ j → j ≤ 3 → Alternative G Z j → Incidence n G D Z j →
      MainTests n G ((b : ℤ) + 1) v D Z j

def Triples (n : ℕ) : Prop :=
  ∀ {G : Family} {b p : ℕ} {v : ℤ} {D Z : Block}, MiddlePartition.Frame n G b p v D Z →
    Z.card = 3 → TripleTests n G b p D

/-- Adapter for all three prior unequal-height routes. -/
theorem tests (triples : Triples n) (larger : Larger n)
    (d : MiddlePartition.Frame n F a i u B Y) :
    MiddlePartition.Tests n F a i u B Y := by
  have run (hk : Y.card = 3) (hh : 4 ≤ B.card) :=
    unequal_bound d hk hh (triples d hk)
  exact ⟨fun hk hh => equal_bound d hk hh (triples d hk),
    fun hk hh _ _ => run hk hh, fun hk hh _ _ _ _ => run hk hh,
    fun hk hh _ => run hk hh, larger d⟩

/-- The indexed middle-board reduction. The three arguments after the
board range are precisely the remaining second-minimum tests at two,
three and at least four. -/
theorem indexed (lo : 22 ≤ n) (hi : n ≤ 299) (pairs : PairCase n)
    (triples : Triples n) (larger : Larger n) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) :=
  MiddlePartition.indexed lo hi (preliminary lo pairs) (fun d => tests triples larger d)

end Conjectures.Erdos272.Middle.MiddleBridge
