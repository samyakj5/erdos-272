module

public import LeanNext.SmallBridgeScalar

/-! Combine the ordinary deficit comparison with either the full regular cap,
or both alternatives of the second witness. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgePlus
open Finset WorstPoint Holes ShortBound CoverGraph SmallHeight
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n P : ℕ} {B Y D : Block} {c u : ℤ}

theorem partial_more (w : Witness F n c B) (size : D.card ≤ Y.card) (lo : 6 ≤ B.card) :
    (B.card-5)*(2*(crooked F).card) + (B.card-5)*left F n B.card c ≤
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
  have link : left F n B.card c + (through (crooked F) c).card = firstPrice n B.card := by
    unfold left
    rw [← eq']
    omega
  obtain ⟨p,hp⟩ := w.data
  have bill := clip_two hp size lo
  rw [PairRay.Hit.split_mass (crooked F) c,eq]
  rw [eq] at sum
  linarith only [bill,Nat.mul_le_mul_left (B.card-5) (raised_two w D),
    congrArg (fun x => (B.card-5)*x) link,congrArg (fun x => (B.card-5)*x) sum]

def plain (n k h P : ℕ) :=
  paid false n (h-5) (k-1-2) (n/(h-2)) (P+4*(1+(SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h))))
    (secondPrice n (k-1)) (4*(SmallHeight.pairs n+1+(n-1)/4))
    (steps (k-1) (k-1) (n-1)) (fees n h) (demand n h)

theorem of_plain (w : Witness F n c B) (r : Second F c u Y) (low : 4 ≤ Y.card)
    (lt : Y.card < B.card) (room : 2*Y.card ≤ n) (hn : 220 ≤ n) (hu : n ≤ 299)
    (hm : 16 ≤ B.card) (ht : B.card ≤ 27)
    (reg : 4*(regular F).card+deficit n (ordinary F) ≤ P)
    (pass : plain n Y.card B.card P = true) : F.card ≤ szabo n := by
  by_contra! bad
  have need := (demands w r low hn hu hm ht bad).1
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  have price := HighAvoid.avoiders w r
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [← eq,HighAvoid.allowance,HighAvoid.width,ite_eq_left lt] at price
  obtain ⟨p,data⟩ := w.data
  have space := data.atlas.space
  have cut := data.atlas.cut
  have area : (exterior n (ordinary F)).card*(2*n-(exterior n (ordinary F)).card) ≤
      deficit n (ordinary F) := by omega
  have bill := SmallHeight.weighted_away w r lt room (by omega) (by omega)
  have ok : paid false n (B.card-5) (Y.card-1-2) (n/(B.card-2))
      (P+4*(1+((n-1).choose 2-(n-1-B.card).choose 2)))
      (secondPrice n (Y.card-1)) (4*szabo n)
      (HighAvoid.layers (Y.card-1) (Y.card-1) (n-1)) (fees n B.card) (demand n B.card) = true := by
    simpa only [plain,steps_eq,szabo,base,Nat.choose_two_right,SmallHeight.pairs] using pass
  have fit := paid_sound (J := 0) (by omega : 0 < n) price
    (E := fees n B.card) (N := demand n B.card)
    (by simpa only [mul_zero,add_zero] using need) (fun _ => rfl)
    (by omega) area (by simpa only [mul_zero,add_zero] using bill) ok
  have family := w.divide
  omega

def full (n k h : ℕ) :=
  paid true n (h-5) (k-2) (n/(h-2)) (regularCap n k+4)
    (wideRaised n k h + (SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h))) (4*(SmallHeight.pairs n+1+(n-1)/4))
    (widePlain n k h) (fees n h) (demand n h+460*(SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h)))

theorem of_full (w : Witness F n c B) (r : Second F c u Y)
    (low : 4 ≤ Y.card) (hk : Y.card ≤ B.card) (hm : 16 ≤ B.card) (ht : B.card ≤ 27)
    (room : 2*Y.card ≤ n) (hn : 220 ≤ n) (hu : n ≤ 299)
    (wide : WorstPoint.Gram.Wide F n Y.card)
    (pass : full n Y.card B.card = true) : F.card ≤ szabo n := by
  by_contra! bad
  have need := (demands w r low hn hu hm ht bad).2
  have hi : n ≤ 368 := by omega
  have lo : 6 ≤ B.card := by omega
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
  have bill := (partial_more w size lo).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right second _)) _)
  obtain ⟨p,data⟩ := w.data
  have space := data.atlas.space
  have cut := data.atlas.cut
  have area : (exterior n (ordinary F)).card*(2*n-(exterior n (ordinary F)).card) ≤
      deficit n (ordinary F) := by omega
  have ok : paid true n (B.card-5) (Y.card-2) (n/(B.card-2)) (regularCap n Y.card+4)
      (wideRaised n Y.card B.card + firstPrice n B.card) (4*szabo n)
      (widePlain n Y.card B.card) (fees n B.card)
      (demand n B.card + 460*firstPrice n B.card) = true := by
    simpa only [full,firstPrice,szabo,base,Nat.choose_two_right,SmallHeight.pairs] using pass
  have fit := paid_sound (by omega : 0 < n) cap need (by intro e; cases e)
    (by omega) area bill ok
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl hk
  have sum := split_regular F
  omega

def test (n k h : ℕ) :=
  plain n k h (regularCap n k) ||
    (plain n k h (WorstPoint.Gram.base n (k+1)+8*h) && full n k h)

theorem raised (w : Witness F n c B) (r : Second F c u Y)
    (low : 4 ≤ Y.card) (lt : Y.card < B.card) (hm : 16 ≤ B.card) (ht : B.card ≤ 27)
    (room : 2*Y.card ≤ n) (hn : 220 ≤ n) (hu : n ≤ 299)
    (pass : test n Y.card B.card = true) : F.card ≤ szabo n := by
  simp only [test,Bool.or_eq_true,Bool.and_eq_true] at pass
  rcases pass with p|⟨narrow,wide⟩
  · exact of_plain w r low lt room hn hu hm ht
      (r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl lt.le) p
  by_cases alt : WorstPoint.Gram.Wide F n Y.card
  · exact of_full w r low lt.le hm ht room hn hu alt wide
  exact of_plain w r low lt room hn hu hm ht (short_cap w r lt low room alt) narrow

end
end Conjectures.Erdos272.Middle.SmallBridgePlus
