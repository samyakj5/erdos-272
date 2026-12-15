module

public import LeanNext.ADJointBeyond

/-! paper/tex/pairs.tex, Lemmas lem:pairs-clipped and lem:pairs-graph.
Subtract distinct exterior marks, taking account of coincidences between
the first multiples associated with different steps. A step with no
exterior certificate already saves its mark in the divisor count. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointMarks
open Finset WorstPoint CoverGraph ReserveGrid PairRay
open ADJointBeyond (first)
open scoped BigOperators Classical
noncomputable section

variable {n m u v d : ℕ} {F G : Family} {W I : Block} {c x y : ℤ} {b : Bool}

def steps (g u v : ℕ) := g.divisors.filter fun d => 1 < d ∧ first u d ≤ v
def cost (g u v : ℕ) :=
  let D := steps g u v
  (∑ d ∈ D, d.primeFactors.card) - (D.image (first u)).card

def length (n : ℕ) (x y : ℤ) (b : Bool) :=
  if b then ((n:ℤ)-y).toNat else (x-1).toNat

def part (A : Block) (x y : ℤ) (b : Bool) := A.filter fun z => if b then y ≤ z else z ≤ x

theorem parts (lt : x < y) (A : Block) :
    (part A x y false).card + (part A x y true).card ≤ A.card := by
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  rw [disjoint_left]
  intro z ha hb
  have left : z ≤ x := (mem_filter.mp ha).2
  have right : y ≤ z := (mem_filter.mp hb).2
  omega

set_option maxHeartbeats 1500000 in
theorem side (w : Witness F n c W) (hi' : I ∈ visitors F c 1)
    (lt : x < y) (hx : x ∈ I) (hy : y ∈ I) (sub : G ⊆ avoidRows F c)
    (b : Bool) (u : ℕ) (eq : ADJointBeyond.margin I x y b = u)
    (cap : length n x y b ≤ v) :
    (∑ d ∈ (y-x).natAbs.divisors, (exts G x y d b).card) ≤
      cost (y-x).natAbs u v + (part (ADJointOuter.used G n c I x y) x y b).card := by
  let g := (y-x).natAbs
  let D := steps g u v
  let T := fun d => exts G x y d b
  let K := D.filter fun d => ¬ (T d).Nonempty
  let A := part (ADJointOuter.used G n c I x y) x y b
  let H := (D.image (first u)).filter fun j => mark x y j b ∈ A
  have seen (d : ℕ) (ne : (T d).Nonempty) : mark x y (first u d) b ∈ A ∧ first u d ≤ v := by
    have hit := ADJointBeyond.actual w hi' lt hx hy sub ne
    rw [eq] at hit
    have board := mem_board.mp (mem_sdiff.mp (mem_erase.mp (mem_filter.mp hit).1).2).1
    refine ⟨mem_filter.mpr ⟨hit,?_⟩,?_⟩
    · cases b <;> simp [mark]
    cases b <;> simp only [mark,length,Bool.false_eq_true,↓reduceIte] at cap board <;> omega
  have sf : G ⊆ F := fun _ hs => (mem_crooked.mp (mem_avoids.mp (sub hs)).1).1
  have replace : (∑ d ∈ g.divisors, (T d).card) = ∑ d ∈ D, (T d).card := by
    symm
    apply sum_subset (filter_subset ..)
    intro d hd out
    rw [card_eq_zero,← not_nonempty_iff_eq_empty]
    intro ne
    obtain ⟨S,hs⟩ := ne
    obtain ⟨_,p,hp⟩ := mem_filter.mp hs
    exact out (mem_filter.mpr ⟨hd,Nat.nonempty_primeFactors.mp ⟨p,hp.prime⟩,
      (seen d ⟨S,hs⟩).2⟩)
  have holes : (∑ d ∈ D, (T d).card) + K.card ≤ ∑ d ∈ D, d.primeFactors.card := by
    have each (d : ℕ) (hd : d ∈ D) :
        (T d).card + (if ¬ (T d).Nonempty then 1 else 0) ≤ d.primeFactors.card := by
      split
      next no =>
        rw [not_nonempty_iff_eq_empty.mp no,card_empty,zero_add]
        exact card_pos.mpr (Nat.nonempty_primeFactors.mpr (mem_filter.mp hd).2.1)
      rw [Nat.add_zero]
      exact exts_bound (w.good.sub sf) lt d b
    simpa only [sum_add_distrib,sum_boole,Nat.cast_id,K] using sum_le_sum each
  have pool : D.image (first u) ⊆ H ∪ K.image (first u) := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    by_cases ne : (T d).Nonempty
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,(seen d ne).1⟩)
    exact mem_union_right _ (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,ne⟩,rfl⟩)
  have small : H.card ≤ A.card := by
    apply count_inj (fun j => mark x y j b)
    · exact fun _ h => (mem_filter.mp h).2
    intro i _ j _ e
    cases b <;> simp [mark] at e <;> omega
  have bound : (D.image (first u)).card ≤ A.card + K.card :=
    (card_le_card pool).trans ((card_union_le _ _).trans (Nat.add_le_add small card_image_le))
  change (∑ d ∈ g.divisors, (T d).card) ≤
    (∑ d ∈ D, d.primeFactors.card) - (D.image (first u)).card + A.card
  omega

end
end Conjectures.Erdos272.Middle.ADJointMarks
