module

public import LeanNext.UnequalHigh

/-!
paper/tex/pairs.tex, Proposition prop:pairs-long and equation eq:pairs-window.
For ordinary avoiders to the right of the centre, count the short cells
in the corner of the endpoint rectangle. Their full triangular deduction
also implies the weaker square deduction used in the numeric comparison.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.OpeningRectangle
open Finset WorstPoint CoverGraph
open scoped Classical

variable {F G : Family} {B : Block} {n p b t : ℕ} {c : ℤ}

/-- Inside the rectangle, the lattice points with coordinate sum strictly
below t are indexed by the increasing pairs of integers from 0 through t. -/
theorem cells (f g : Block → ℤ) (hp : t ≤ p) (hb : t ≤ b)
    (pos : ∀ S ∈ G, 0 ≤ f S ∧ f S < p ∧ 0 ≤ g S ∧ g S < b ∧ (t : ℤ) ≤ f S + g S)
    (inj : ∀ S ∈ G, ∀ T ∈ G, f S = f T → g S = g T → S = T) :
    2 * G.card + t^2 + t ≤ 2 * p * b := by
  let A := Icc (0 : ℤ) ((p : ℤ)-1) ×ˢ Icc (0 : ℤ) ((b : ℤ)-1)
  let D := A.filter fun q => q.1 + q.2 < (t : ℤ)
  let V := Icc (0 : ℤ) (t : ℤ)
  have missed : (pairs V).card ≤ D.card := by
    apply count_inj (fun q => (q.1, (t : ℤ)-q.2))
    · intro q hq
      simp only [mem_pairs, V, mem_Icc] at hq
      simp only [D, A, mem_filter, mem_product, mem_Icc]
      omega
    intro q _ r _ eq
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    dsimp only at h₁ h₂
    exact Prod.ext h₁ (by omega)
  have occupied : G.card ≤ (A \ D).card := by
    apply count_inj (fun S => (f S, g S))
    · intro S hs
      have := pos S hs
      simp only [mem_sdiff, D, A, mem_filter, mem_product, mem_Icc]
      omega
    intro S hs T ht eq
    exact inj S hs T ht (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have whole : A.card = p*b := by
    unfold A
    rw [card_product, Int.card_Icc, Int.card_Icc]
    exact congrArg₂ (· * ·) (by omega) (by omega)
  have split : (A \ D).card + D.card = p*b :=
    (card_sdiff_add_card_eq_card (show D ⊆ A from filter_subset ..)).trans whole
  have triangle := pairs_card V
  rw [show V.card = t+1 by unfold V; rw [Int.card_Icc]; omega] at triangle
  nlinarith only [missed, occupied, split, triangle]

/-- Put the origin at the largest permitted left endpoint and smallest
permitted right endpoint. Each step in either direction adds one term. -/
theorem sharp (w : Witness F n c B)
    (right : ∀ S ∈ avoids (ordinary F) c,
      c < lo S ∧ lo S ≤ c + p ∧ (n : ℤ) + 1 - b ≤ hi S)
    (hp : c + p + B.card ≤ (n : ℤ) + 1) (hb : c + b + B.card ≤ (n : ℤ) + 1) :
    2 * (avoids (ordinary F) c).card + (p+b+B.card-(n-c.toNat)-2)^2 +
      (p+b+B.card-(n-c.toNat)-2) ≤ 2 * p * b := by
  let G := avoids (ordinary F) c
  have sub : G ⊆ F := (avoids_sub _ _).trans (step_sub Subset.rfl 1)
  have line (S : Block) (hs : S ∈ G) : Line S 1 :=
    byStep_line (F := F) Subset.rfl (avoids_sub _ _ hs)
  have hc := mem_board.mp w.point
  apply cells (G := G) (p := p) (b := b) (t := p+b+B.card-(n-c.toNat)-2)
    (fun S => c + p - lo S) (fun S => hi S + (b : ℤ) - (n : ℤ) - 1) (by omega) (by omega)
  · intro S hs
    have ends := right S hs
    have upper := (mem_board.mp (w.inside (sub hs) (hi_mem (line S hs).ne))).2
    have size := w.lower S (mem_avoids.mpr ⟨sub hs, (mem_avoids.mp hs).2⟩)
    have length := (line S hs).width
    rw [Nat.cast_one, mul_one] at length
    omega
  intro S hs T ht loeq hieq
  exact (line S hs).ext (line T ht) (by omega) (by omega)

theorem bound (w : Witness F n c B)
    (right : ∀ S ∈ avoids (ordinary F) c,
      c < lo S ∧ lo S ≤ c + p ∧ (n : ℤ) + 1 - b ≤ hi S)
    (hp : c + p + B.card ≤ (n : ℤ) + 1) (hb : c + b + B.card ≤ (n : ℤ) + 1) :
    2 * (avoids (ordinary F) c).card + (p+b+B.card-(n-c.toNat)-2)^2 ≤ 2 * p * b :=
  (Nat.le_add_right _ _).trans (sharp w right hp hb)

end Conjectures.Erdos272.Middle.OpeningRectangle
