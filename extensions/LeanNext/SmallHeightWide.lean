module

public import LeanNext.SmallHeightSix

/-! Pay one unit on every rooted row, irrespective of its size.
Only rows missing the root need to pay a second unit. Their clipping
cost uses the larger first minimum throughout. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint Holes ShortBound
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n : ℕ} {B Y D : Block} {c u : ℤ}

theorem raised_two (w : Witness F n c B) (D : Block) :
    (through (crooked F) c).card ≤ PairRay.Hit.totalHit D (through (crooked F) c) 2 := by
  have bound (S : Block) (hs : S ∈ through (crooked F) c) :
      1 ≤ PairRay.Hit.raised D 2 S := by
    obtain ⟨sf,no⟩ := mem_crooked.mp (mem_through.mp hs).1
    unfold PairRay.Hit.raised
    split
    · exact le_min (by decide) (card_pos.mpr (fringe_ne (w.good.ne w.many sf) no))
    decide
  simpa only [PairRay.Hit.totalHit,sum_const,smul_eq_mul,mul_one] using sum_le_sum bound

def firstPrice (n h : ℕ) := (n-1).choose 2 - (n-1-h).choose 2

theorem partial_two (w : Witness F n c B) (size : D.card ≤ Y.card) (lo : 6 ≤ B.card) :
    (B.card-5)*(2*(crooked F).card) ≤
      (B.card-5)*(PairRay.Hit.totalHit D (crooked F) 2 + firstPrice n B.card) +
      (2*deficit n (ordinary F) +
        4*(B.card-5)*(n/(B.card-2))*(exterior n (ordinary F)).card +
        2*(Y.card-2)*(B.card-5)*(n/(B.card-2))) := by
  have eq : avoids (crooked F) c = gaps F c := by
    ext T
    simp only [gaps,mem_crooked,mem_avoids]
    tauto
  have eq' : through (crooked F) c = crooked (through F c) := by
    ext T
    simp only [mem_crooked,mem_through]
    tauto
  have sum : (through (crooked F) c).card + (avoids (crooked F) c).card =
      (crooked F).card := card_filter_add_card_filter_not _
  have plain := PairRay.rooted w.good w.inside w.point w.misses
  have bound : (through (crooked F) c).card ≤ firstPrice n B.card := by
    rw [eq',firstPrice]
    omega
  obtain ⟨p,hp⟩ := w.data
  have bill := clip_two hp size lo
  rw [PairRay.Hit.split_mass (crooked F) c,eq]
  rw [eq] at sum
  linarith only [bill,Nat.mul_le_mul_left (B.card-5) (raised_two w D),
    Nat.mul_le_mul_left (B.card-5) bound,congrArg (fun x => (B.card-5)*x) sum]

def widePlain (n k h : ℕ) :=
  WorstPoint.Gram.slots k h*(n+1) - WorstPoint.Gram.slots k h*(k-2)

def wideRaised (n k h : ℕ) :=
  WorstPoint.Gram.slots k h*(n+4)+k*24 - WorstPoint.Gram.slots k h*(k-2)

def heavyWide (n k h : ℕ) :=
  scalar n (h-5) (k-2) (n/(h-2)) (regularCap n k+4)
    (wideRaised n k h + firstPrice n h) (4*szabo n) (widePlain n k h)

theorem of_heavyWide (w : Witness F n c B) (r : Second F c u Y)
    (low : 4 ≤ Y.card) (hk : Y.card ≤ B.card) (lo : 6 ≤ B.card)
    (room : 2*Y.card ≤ n) (hi : n ≤ 368)
    (wide : WorstPoint.Gram.Wide F n Y.card)
    (ok : heavyWide n Y.card B.card = true) : F.card ≤ szabo n := by
  obtain ⟨I,X,T,z⟩ := wide
  have height := (card_le_card (w.inside (mem_avoids.mp w.misses).1)).trans_eq (card_board n)
  have sub : crooked F ⊆ F := filter_subset ..
  have hd := PairRay.Channel.rates hi (by decide : 2 ≤ 2) (by decide)
  have cost := WorstPoint.Gram.lagoonCombine w r hd sub z low hk height room
  have single := WorstPoint.Gram.lagoonCombine w r (PairRay.Ridge.single n) sub z low hk height room
  have cap : (crooked F).card ≤ widePlain n Y.card B.card := by
    have := basic_hit w (G := crooked F) Subset.rfl (I ∪ X)
    simp only [Nat.mul_zero,Nat.add_zero] at single
    unfold widePlain
    omega
  have second : PairRay.Hit.totalHit (I ∪ X) (crooked F) 2 ≤ wideRaised n Y.card B.card := by
    change PairRay.Hit.totalHit (I ∪ X) (crooked F) 2 +
      WorstPoint.Gram.slots Y.card B.card*(Y.card-2) ≤
      WorstPoint.Gram.slots Y.card B.card*(n+4)+Y.card*24 at cost
    unfold wideRaised
    omega
  have size : (I ∪ X).card ≤ Y.card :=
    (card_union_le ..).trans (by have := z.either; have := z.add; omega)
  have bill := (partial_two w size lo).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right second _)) _)
  obtain ⟨p,data⟩ := w.data
  have space := data.atlas.space
  have cut := data.atlas.cut
  have area : (exterior n (ordinary F)).card*(2*n-(exterior n (ordinary F)).card) ≤
      deficit n (ordinary F) := by omega
  have paid := scalar_sound (by omega : 0 < n) (by omega : 0 < B.card-5)
    cap (by omega) area bill ok
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl hk
  have sum := split_regular F
  omega

end
end Conjectures.Erdos272.Middle.SmallHeight
