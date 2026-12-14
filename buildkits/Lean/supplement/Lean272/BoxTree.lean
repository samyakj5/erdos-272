module

public import Conjectures.Erdos272.ReduceSecond

/-! Integer subdivision in the range traversal following equation lg:box.
A certificate is data.  Its checker computes the children, so a certificate
cannot skip a gap, omit a sibling, or declare an open residual successful.
Price rules require separate pointwise proofs for the intended domain. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.BoxTree

abbrev Point (m : ℕ) := Fin m → ℤ

/-- Closed integer intervals. A reversed interval represents an empty box. -/
structure Box (m : ℕ) where
  lo : Point m
  hi : Point m

variable {m : ℕ} {Tag : Type}

namespace Box

def Holds (B : Box m) (x : Point m) : Prop :=
  ∀ j, B.lo j ≤ x j ∧ x j ≤ B.hi j

def below (B : Box m) (i : Fin m) (t : ℤ) : Box m :=
  ⟨B.lo, fun j => if j = i then min (B.hi j) t else B.hi j⟩

def above (B : Box m) (i : Fin m) (t : ℤ) : Box m :=
  ⟨fun j => if j = i then max (B.lo j) t else B.lo j, B.hi⟩

variable {B : Box m} {x : Point m} {i : Fin m} {t : ℤ}

theorem holds_below : (B.below i t).Holds x ↔ B.Holds x ∧ x i ≤ t := by
  constructor
  · intro h
    have hi : x i ≤ min (B.hi i) t := by simpa [below] using (h i).2
    refine ⟨?_, (le_min_iff.mp hi).2⟩
    intro j
    by_cases hj : j = i
    · subst j
      exact ⟨(h i).1, (le_min_iff.mp hi).1⟩
    simpa [below, hj] using h j
  · rintro ⟨h, ht⟩ j
    by_cases hj : j = i
    · subst j
      simpa [below] using And.intro (h i).1 (le_min (h i).2 ht)
    simpa [below, hj] using h j

theorem holds_above : (B.above i t).Holds x ↔ B.Holds x ∧ t ≤ x i := by
  constructor
  · intro h
    have hi : max (B.lo i) t ≤ x i := by simpa [above] using (h i).1
    refine ⟨?_, (max_le_iff.mp hi).2⟩
    intro j
    by_cases hj : j = i
    · subst j
      exact ⟨(max_le_iff.mp hi).1, (h i).2⟩
    simpa [above, hj] using h j
  · rintro ⟨h, ht⟩ j
    by_cases hj : j = i
    · subst j
      simpa [above] using And.intro (max_le (h i).1 ht) (h i).2
    simpa [above, hj] using h j

theorem split_iff (i : Fin m) (t : ℤ) :
    B.Holds x ↔ (B.below i t).Holds x ∨ (B.above i (t + 1)).Holds x := by
  rw [holds_below, holds_above]
  constructor
  · intro h
    by_cases ht : x i ≤ t
    · exact Or.inl ⟨h, ht⟩
    exact Or.inr ⟨h, by omega⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

theorem split_disjoint (hl : (B.below i t).Holds x)
    (hr : (B.above i (t + 1)).Holds x) : False := by
  have h₁ := (holds_below.mp hl).2
  have h₂ := (holds_above.mp hr).2
  omega

/-- A legal cut gives exactly the adjacent endpoints and strict progress. -/
theorem split_endpoints (ht : B.lo i ≤ t ∧ t < B.hi i) :
    (B.below i t).hi i = t ∧ (B.above i (t + 1)).lo i = t + 1 ∧
    (B.below i t).hi i < B.hi i ∧ B.lo i < (B.above i (t + 1)).lo i := by
  have h₁ : (B.below i t).hi i = t := by
    simp [below, min_eq_right ht.2.le]
  have h₂ : (B.above i (t + 1)).lo i = t + 1 := by
    simp [above, max_eq_right (show B.lo i ≤ t + 1 by omega)]
  exact ⟨h₁, h₂, by omega, by omega⟩

end Box

/-- A tag selects a proved local calculation. A cap need only hold if
the target fails. This permits contractions that discard good points. -/
structure Rules (m : ℕ) (Tag : Type) where
  close : Tag → Box m → Bool
  cap : Tag → Box m → Fin m → ℤ → Bool

structure Rules.Sound (R : Rules m Tag) (domain valid : Point m → Prop) : Prop where
  close : ∀ a B, R.close a B = true →
    ∀ x, B.Holds x → domain x → valid x
  cap : ∀ a B i u, R.cap a B i u = true →
    ∀ x, B.Holds x → domain x → ¬ valid x → x i ≤ u

inductive Tree (m : ℕ) (Tag : Type) where
  | empty (i : Fin m)
  | leaf (a : Tag)
  | tighten (a : Tag) (i : Fin m) (u : ℤ) (child : Tree m Tag)
  | split (i : Fin m) (t : ℤ) (left right : Tree m Tag)

/-- Arbitrary finite nesting, with both children checked at each cut. -/
def Tree.check (R : Rules m Tag) (B : Box m) : Tree m Tag → Bool
  | .empty i => decide (B.hi i < B.lo i)
  | .leaf a => R.close a B
  | .tighten a i u child =>
      R.cap a B i u && child.check R (B.below i u)
  | .split i t left right =>
      decide (B.lo i ≤ t ∧ t < B.hi i) &&
        (left.check R (B.below i t) && right.check R (B.above i (t + 1)))

theorem Tree.sound {R : Rules m Tag} {domain valid : Point m → Prop}
    (laws : R.Sound domain valid) {B : Box m} {tree : Tree m Tag}
    (ok : tree.check R B = true) {x : Point m} (hx : B.Holds x) (hd : domain x) :
    valid x := by
  induction tree generalizing B with
  | empty i =>
      simp only [Tree.check, decide_eq_true_eq] at ok
      exact False.elim (ok.not_ge ((hx i).1.trans (hx i).2))
  | leaf a => exact laws.close a B ok x hx hd
  | tighten a i u child ih =>
      simp only [Tree.check, Bool.and_eq_true] at ok
      by_contra hv
      have hu := laws.cap a B i u ok.1 x hx hd hv
      exact hv (ih ok.2 (Box.holds_below.mpr ⟨hx, hu⟩))
  | split i t left right ihl ihr =>
      simp only [Tree.check, Bool.and_eq_true] at ok
      rcases (Box.split_iff i t).mp hx with hl | hr
      · exact ihl ok.2.1 hl
      · exact ihr ok.2.2 hr

/-- Arithmetic behind lg:box. All subtractions are signed, including
the bias. No natural subtraction can truncate a small comparison. -/
theorem strict_deficit {D D₁ target M delta reserve g : ℤ}
    (hD : D - 4 * D₁ ≤ 13)
    (hbad : target + 1 ≤ M - D₁ - delta + reserve + g) :
    D < 4 * g - (4 * (target - M + delta - reserve) - 13) := by
  omega

/-- A price computation g that is enabled only on its certified boxes.
Coordinate i is the deficit D, with comparison D < 4g - b. -/
def prices (i : Fin m) (b : ℤ) (enabled : Tag → Box m → Bool)
    (g : Tag → Box m → ℤ) : Rules m Tag where
  close a B := enabled a B && decide (4 * g a B - b ≤ B.lo i)
  cap a B j u := enabled a B && decide (j = i ∧ 4 * g a B - b ≤ u + 1)

theorem prices_sound {domain valid : Point m → Prop} {i : Fin m} {b : ℤ}
    {enabled : Tag → Box m → Bool} {g : Tag → Box m → ℤ}
    (price : ∀ a B, enabled a B = true →
      ∀ x, B.Holds x → domain x → ¬ valid x → x i < 4 * g a B - b) :
    (prices i b enabled g).Sound domain valid := by
  constructor
  · intro a B ok x hx hd
    simp only [prices, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_contra hv
    exact (price a B ok.1 x hx hd hv).not_ge (ok.2.trans (hx i).1)
  · intro a B j u ok x hx hd hv
    simp only [prices, Bool.and_eq_true, decide_eq_true_eq] at ok
    have ht := price a B ok.1 x hx hd hv
    rw [ok.2.1]
    have hu := ok.2.2
    omega

/-! A two-dimensional application. The target at (k,h) quantifies over
all families with these ordered witness sizes. Thus even a choice among
tied maxima suffices. A finer geometry tree can serve inside a leaf. -/

def sizes (k h : ℕ) : Point 2 := fun i => if i = 0 then (k : ℤ) else (h : ℤ)

def initial (n : ℕ) : Box 2 := ⟨fun _ => 2, fun _ => (n : ℤ)⟩

def Ordered (x : Point 2) : Prop := x 0 ≤ x 1

def AtSizes (n : ℕ) (x : Point 2) : Prop :=
  ∀ (F : Family) (c u : ℤ) (B Y : Block),
    WorstPoint.Witness F n c B → WorstPoint.Second F c u Y →
      x = sizes Y.card B.card → F.card ≤ szabo n

/-- Reduces the whole nonstar search to a checked tree on two integer
coordinates. Requires the actual local rule proofs and an accepted tree. -/
theorem bound_of_tree {n : ℕ} (hn : 2 ≤ n) {R : Rules 2 Tag}
    (laws : R.Sound Ordered (AtSizes n)) {tree : Tree 2 Tag}
    (ok : tree.check R (initial n) = true) {F : Family} (hf : Good F) (hb : Inside n F) :
    F.card ≤ szabo n := by
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x, hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c, B, w⟩ := WorstPoint.exists_witness hf hb (by omega) hm hs
  obtain ⟨u, Y, r, hy, hk⟩ := w.choose_second hn
  have hB : B.card ≤ n := by
    have h := Finset.card_le_card (hb (mem_avoids.mp w.misses).1)
    rwa [card_board] at h
  have hx : (initial n).Holds (sizes Y.card B.card) := by
    intro i
    change 2 ≤ (if i = 0 then (Y.card : ℤ) else (B.card : ℤ)) ∧
      (if i = 0 then (Y.card : ℤ) else (B.card : ℤ)) ≤ (n : ℤ)
    split <;> omega
  have hd : Ordered (sizes Y.card B.card) := by
    simp [Ordered, sizes, hk]
  exact Tree.sound laws ok hx hd F c u B Y w r rfl

end Conjectures.Erdos272.Middle.BoxTree
