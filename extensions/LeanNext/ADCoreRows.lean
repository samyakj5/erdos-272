module

public import LeanNext.UnequalOpenings
public import LeanNext.OpeningRectangle

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two and
the endpoint rectangle in eq:pairs-window. Count both missing corners
of the ordinary avoiding intervals. The first avoidance height rules
out short rows and the longest occupied interval rules out long rows.
The existence of one occupied cell separates the two corners. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADCoreRows
open Finset WorstPoint UnequalOpenings
open scoped Classical

variable {F G : Family} {B H K : Block} {n p b t : ℕ} {c : ℤ}

/-- Coordinates count the displacements from the shortest corner.
The reflected coordinates count displacements from the longest one. -/
theorem rectangle {m : ℕ} (x y : Block → ℤ)
    (tp : t ≤ p) (tb : t ≤ b) (mp : m ≤ p) (mb : m ≤ b) (ne : G.Nonempty)
    (pos : ∀ S ∈ G, 0 ≤ x S ∧ x S < p ∧ 0 ≤ y S ∧ y S < b ∧
      (t : ℤ) ≤ x S + y S ∧ (m : ℤ) ≤ (p : ℤ)+b-2-x S-y S)
    (inj : ∀ S ∈ G, ∀ T ∈ G, x S = x T → y S = y T → S = T) :
    2*G.card + t*(t+1) + m*(m+1) ≤ 2*p*b := by
  let A := Icc (0 : ℤ) ((p : ℤ)-1) ×ˢ Icc (0 : ℤ) ((b : ℤ)-1)
  let D := A.filter fun z => z.1 + z.2 < (t : ℤ)
  let E := A.filter fun z => (p : ℤ)+b-2-z.1-z.2 < (m : ℤ)
  let V := Icc (0 : ℤ) (t : ℤ)
  let W := Icc (0 : ℤ) (m : ℤ)
  have low : (pairs V).card ≤ D.card := by
    apply count_inj (fun z => (z.1,(t : ℤ)-z.2))
    · intro z hz
      simp only [mem_pairs,V,mem_Icc] at hz
      simp only [D,A,mem_filter,mem_product,mem_Icc]
      omega
    intro z _ r _ eq
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    dsimp only at h₁ h₂
    exact Prod.ext h₁ (by omega)
  have high : (pairs W).card ≤ E.card := by
    apply count_inj (fun z => ((p : ℤ)-1-z.1,(b : ℤ)-1-m+z.2))
    · intro z hz
      simp only [mem_pairs,W,mem_Icc] at hz
      simp only [E,A,mem_filter,mem_product,mem_Icc]
      omega
    intro z _ r _ eq
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    dsimp only at h₁ h₂
    exact Prod.ext (by omega) (by omega)
  have apart : Disjoint D E := by
    obtain ⟨S,hs⟩ := ne
    have cell := pos S hs
    apply disjoint_left.mpr
    intro z hd he
    have a := (mem_filter.mp hd).2
    have b := (mem_filter.mp he).2
    omega
  have occupied : G.card ≤ (A \ (D ∪ E)).card := by
    apply count_inj (fun S => (x S,y S))
    · intro S hs
      have h := pos S hs
      simp only [mem_sdiff,mem_union,D,E,A,mem_filter,mem_product,mem_Icc]
      omega
    intro S hs T ht eq
    exact inj S hs T ht (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have sub : D ∪ E ⊆ A := union_subset (filter_subset ..) (filter_subset ..)
  have whole : A.card = p*b := by
    unfold A
    rw [card_product,Int.card_Icc,Int.card_Icc]
    exact congrArg₂ (· * ·) (by omega) (by omega)
  have split := (card_sdiff_add_card_eq_card sub).trans whole
  rw [card_union_of_disjoint apart] at split
  have first := pairs_card V
  have last := pairs_card W
  rw [show V.card = t+1 by unfold V; rw [Int.card_Icc]; omega] at first
  rw [show W.card = m+1 by unfold W; rw [Int.card_Icc]; omega] at last
  nlinarith only [low,high,occupied,split,first,last]

/-- The two triangular penalties hold simultaneously for all the
actual ordinary avoiding intervals on the right of the centre. -/
theorem corner_exact {m : ℕ} (w : Witness F n c B)
    (f : UnequalOpenings.Frame F n c H K p b)
    (left : m ≤ p) (right : m ≤ b)
    (short : ∀ T ∈ avoids (ordinary F) c, T.card + m ≤ n-c.toNat) :
    2*(avoids (ordinary F) c).card +
      (p+b+B.card-(n-c.toNat)-2)*(p+b+B.card-(n-c.toNat)-2+1) +
      m*(m+1) ≤ 2*p*b := by
  have room := f.room w
  have hc := mem_board.mp w.point
  apply rectangle (G := avoids (ordinary F) c) (t := p+b+B.card-(n-c.toNat)-2)
    (fun S => c+p-lo S) (fun S => hi S + (b : ℤ) - (n : ℤ) - 1)
    (by omega) (by omega) left right ⟨H,f.last⟩
  · intro S hs
    have ends := f.bounds _ hs
    have line := ordinary_line hs
    have sub := ordinary_sub _ _ hs
    have upper := (mem_board.mp (w.inside sub (hi_mem line.ne))).2
    have lower := w.lower S (mem_avoids.mpr ⟨sub,(mem_avoids.mp hs).2⟩)
    have lim := short S hs
    have length := line.width
    rw [Nat.cast_one,mul_one] at length
    omega
  intro S hs T ht loeq hieq
  exact (ordinary_line hs).ext (ordinary_line ht) (by omega) (by omega)

/-- Square form of the estimate for use in the parameter comparison. -/
theorem corner {m : ℕ} (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (left : m ≤ p) (right : m ≤ b)
    (short : ∀ T ∈ avoids (ordinary F) c, T.card + m ≤ n-c.toNat) :
    2*(avoids (ordinary F) c).card + (p+b+B.card-(n-c.toNat)-2)^2 + m*m ≤ 2*p*b := by
  have total := corner_exact w f left right short
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one] at total
  rw [sq]
  omega

/-- If no avoiding row extends the common interval by more than r
terms on *both* sides, the missing upper rectangle may overlap the
short triangle. Its overlap is bounded by the triangle of side
d = max(t−2r−2,0). -/
theorem balanced_exact {r : ℕ} (w : Witness F n c B)
    (f : UnequalOpenings.Frame F n c H K p b) (hp : r < p) (hb : r < b)
    (blocked : ∀ T ∈ avoids (ordinary F) c, lo H - r ≤ lo T ∨ hi T ≤ hi K + r) :
    let t := p+b+B.card-(n-c.toNat)-2
    let d := t-2*r-2
    2*(avoids (ordinary F) c).card + t*(t+1) + 2*(p-r-1)*(b-r-1) ≤
      2*p*b + d*(d+1) := by
  let t := p+b+B.card-(n-c.toNat)-2
  let d := t-2*r-2
  let G := avoids (ordinary F) c
  let x := fun S : Block => lo H-lo S
  let y := fun S : Block => hi S-hi K
  have room := f.room w
  have hc := mem_board.mp w.point
  have tp : t ≤ p := by unfold t; omega
  have tb : t ≤ b := by unfold t; omega
  have pos (S : Block) (hs : S ∈ G) :
      0 ≤ x S ∧ x S < p ∧ 0 ≤ y S ∧ y S < b ∧ (t : ℤ) ≤ x S + y S ∧
        (x S ≤ r ∨ y S ≤ r) := by
    have ends := f.bounds _ hs
    have line := ordinary_line hs
    have sub := ordinary_sub _ _ hs
    have upper := (mem_board.mp (w.inside sub (hi_mem line.ne))).2
    have lower := w.lower S (mem_avoids.mpr ⟨sub,(mem_avoids.mp hs).2⟩)
    have length := line.width
    rw [Nat.cast_one,mul_one] at length
    have start := f.start
    have finish := f.finish
    have cut := blocked S hs
    unfold x y t
    omega
  let A := Icc (0 : ℤ) ((p : ℤ)-1) ×ˢ Icc (0 : ℤ) ((b : ℤ)-1)
  let D := A.filter fun z => z.1 + z.2 < (t : ℤ)
  let E := Icc ((r : ℤ)+1) ((p : ℤ)-1) ×ˢ Icc ((r : ℤ)+1) ((b : ℤ)-1)
  let V := Icc (0 : ℤ) (t : ℤ)
  let W := Icc (0 : ℤ) (d : ℤ)
  have low : (pairs V).card ≤ D.card := by
    apply count_inj (fun z => (z.1,(t : ℤ)-z.2))
    · intro z hz
      simp only [mem_pairs,V,mem_Icc] at hz
      simp only [D,A,mem_filter,mem_product,mem_Icc]
      omega
    intro z _ s _ eq
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    dsimp only at h₁ h₂
    exact Prod.ext h₁ (by omega)
  have overlap : (D ∩ E).card ≤ (pairs W).card := by
    apply count_inj (fun z : Pair => (z.1-r-1,(d : ℤ)+r+1-z.2))
    · intro z hz
      obtain ⟨hd,he⟩ := mem_inter.mp hz
      have small := (mem_filter.mp hd).2
      simp only [E,mem_product,mem_Icc] at he
      simp only [mem_pairs,W,mem_Icc,d]
      omega
    intro z _ s _ eq
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    dsimp only at h₁ h₂
    exact Prod.ext (by omega) (by omega)
  have occupied : G.card ≤ (A \ (D ∪ E)).card := by
    apply count_inj (fun S => (x S,y S))
    · intro S hs
      have h := pos S hs
      simp only [mem_sdiff,mem_union,D,E,A,mem_filter,mem_product,mem_Icc]
      omega
    intro S hs T ht eq
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    dsimp only [x,y] at h₁ h₂
    exact (ordinary_line hs).ext (ordinary_line ht) (by omega) (by omega)
  have sub : D ∪ E ⊆ A := by
    apply union_subset (filter_subset ..)
    intro z hz
    simp only [E,A,mem_product,mem_Icc] at hz ⊢
    omega
  have whole : A.card = p*b := by
    unfold A
    rw [card_product,Int.card_Icc,Int.card_Icc]
    exact congrArg₂ (· * ·) (by omega) (by omega)
  have rect : E.card = (p-r-1)*(b-r-1) := by
    unfold E
    rw [card_product,Int.card_Icc,Int.card_Icc]
    exact congrArg₂ (· * ·) (by omega) (by omega)
  have split := (card_sdiff_add_card_eq_card sub).trans whole
  have union := card_union_add_card_inter D E
  have first := pairs_card V
  have last := pairs_card W
  rw [show V.card = t+1 by unfold V; rw [Int.card_Icc]; omega] at first
  rw [show W.card = d+1 by unfold W; rw [Int.card_Icc]; omega] at last
  change 2*G.card + t*(t+1) + 2*(p-r-1)*(b-r-1) ≤ 2*p*b + d*(d+1)
  nlinarith only [low,overlap,occupied,split,union,rect,first,last]

/-- The simpler form when the common interval extended by r on both
sides has room for a member of minimum size. -/
theorem balanced {r : ℕ} (w : Witness F n c B)
    (f : UnequalOpenings.Frame F n c H K p b) (hp : r < p) (hb : r < b)
    (blocked : ∀ T ∈ avoids (ordinary F) c, lo H - r ≤ lo T ∨ hi T ≤ hi K + r)
    (sep : p+b+B.card-(n-c.toNat)-2 ≤ 2*r+2) :
    2*(avoids (ordinary F) c).card +
      (p+b+B.card-(n-c.toNat)-2)*(p+b+B.card-(n-c.toNat)-2) +
      2*(p-r-1)*(b-r-1) ≤ 2*p*b := by
  have total := balanced_exact w f hp hb blocked
  dsimp only at total
  rw [show p+b+B.card-(n-c.toNat)-2-2*r-2 = 0 by omega,
    Nat.zero_mul,Nat.add_zero,Nat.mul_add,Nat.mul_one] at total
  omega

end Conjectures.Erdos272.Middle.ADCoreRows
