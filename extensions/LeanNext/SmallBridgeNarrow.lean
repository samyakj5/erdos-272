module

public import LeanNext.SmallBridgeLow

/-! Use the cheaper regular cap when the witness is sparse. Otherwise
the shared part of two witnesses pays fewer slots for all rows together. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeLow
open Finset WorstPoint Holes ShortBound CoverGraph
open SevenBridge (scale overhead signed)
open SmallHeight (narrowRoot firstPrice raised_two widePlain wideRaised basic_hit)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n : ℕ} {c u : ℤ} {B D Y : Block}

theorem no_short_root (w : Witness F n c B) (hi : n ≤ 368)
    (large : ∀ S ∈ F, 6 ≤ S.card) :
    40*(crooked (through F c)).card ≤ 10*narrowRoot n B.card +
      17*deficit n (ordinary F) := by
  let G := crooked (through F c)
  have sub : G ⊆ F := (filter_subset ..).trans (through_sub ..)
  have cf : Star G c := fun {_} hs => (mem_through.mp (mem_crooked.mp hs).1).2
  have hw := (mem_avoids.mp w.misses).1
  have size := (card_le_card (w.inside hw)).trans_eq (card_board n)
  have hd := PairRay.Channel.rates hi (by decide : 2 ≤ 2) (by decide)
  have price := PairRay.Ridge.hit hd (w.good.sub sub) (w.inside.sub sub)
    (W := board n) (D := {c}) (fun _ hs => w.inside (sub hs)) Subset.rfl
    cf (mem_singleton_self c) w.point (mem_avoids.mp w.misses).2
    (fun _ hs => w.good.hits hw (sub hs) (w.good.ne w.many hw)) le_rfl
    (show B.card ≤ (board n).card by rw [card_board]; exact size)
  rw [card_board] at price
  change 2*PairRay.Hit.totalHit {c} G 2 + B.card^2 ≤ B.card*(2*n+7)+48 at price
  obtain ⟨p,hp⟩ := w.data
  have os : ordinary F ⊆ F := step_sub (A := regular F) Subset.rfl 1
  have fg := union_subset sub os
  have data : Data n 6 (ordinary F) G p := ⟨hp.atlas,w.inside.sub fg,w.good.sub fg,
    fun _ hs => (mem_crooked.mp hs).2,fun _ hs => large _ (sub hs)⟩
  have cost := SmallBridgeRoot.root_clip data c
  change 40*G.card ≤ _
  unfold narrowRoot
  omega

def compactFee (n k h : ℕ) := if k = 6 then narrowRoot n h else 4*first n h

def compact (n k h : ℕ) :=
  plainTest n k h (WorstPoint.Gram.base n (k+1)+8*h) (compactFee n k h)

theorem of_compact (w : Witness F n c B) (r : Second F c u Y) (low : 4 ≤ Y.card)
    (lt : Y.card < B.card) (room : 2*Y.card ≤ n) (hi : n ≤ 368)
    (lo : 6 ≤ B.card) (nw : ¬WorstPoint.Gram.Wide F n Y.card)
    (pass : compact n Y.card B.card = true) : F.card ≤ szabo n := by
  refine of_plain w r low lt room hi lo (SmallHeight.short_cap w r lt low room nw) ?_ pass
  unfold compactFee
  split
  next eq =>
    have large := ((WorstPoint.Gram.split w r low room).resolve_left nw).large
    rw [eq] at large
    exact no_short_root w hi large
  have := PairRay.rooted w.good w.inside w.point w.misses
  simp only [first,SmallHeight.pairs,Nat.choose_two_right] at *
  omega

theorem partial_all (w : Witness F n c B) (size : D.card ≤ Y.card) (lo : 6 ≤ B.card)
    (pass : signed n B.card = true) :
    scale n*(4*(crooked F).card) ≤ scale n*(2*PairRay.Hit.totalHit D (crooked F) 2 +
      2*firstPrice n B.card+overhead n B.card Y.card) +
      SevenBridge.rate n B.card * deficit n (ordinary F) := by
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
  have bill := SevenBridge.clip hp size lo pass
  rw [PairRay.Hit.split_mass (crooked F) c,eq]
  rw [eq] at sum
  linarith only [bill,Nat.mul_le_mul_left (scale n) (raised_two w D),
    Nat.mul_le_mul_left (scale n) bound,congrArg (fun x => scale n*x) sum]

def full (n k h : ℕ) :=
  signed n h && paid (scale n) (SevenBridge.rate n h) (regularCap n k+4) 0
    (2*wideRaised n k h+2*first n h+overhead n h k) 0
    (widePlain n k h) (4*(SmallHeight.pairs n+1+(n-1)/4))

theorem of_full (w : Witness F n c B) (r : Second F c u Y)
    (low : 4 ≤ Y.card) (hk : Y.card ≤ B.card) (lo : 6 ≤ B.card)
    (room : 2*Y.card ≤ n) (hi : n ≤ 368)
    (wide : WorstPoint.Gram.Wide F n Y.card)
    (ok : full n Y.card B.card = true) : F.card ≤ szabo n := by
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
  simp only [full,Bool.and_eq_true] at ok
  have bill := partial_all w size lo ok.1
  have raw : scale n*(4*(crooked F).card) ≤ scale n*(2*wideRaised n Y.card B.card +
      2*firstPrice n B.card+overhead n B.card Y.card) +
      SevenBridge.rate n B.card * deficit n (ordinary F) := by
    linarith only [bill,Nat.mul_le_mul_left (scale n) second]
  have test : paid (scale n) (SevenBridge.rate n B.card) (regularCap n Y.card+4) 0
      (2*wideRaised n Y.card B.card+2*firstPrice n B.card+overhead n B.card Y.card) 0
      (widePlain n Y.card B.card) (4*szabo n) = true := by
    simpa only [firstPrice,first,SmallHeight.pairs,Nat.choose_two_right,szabo,base] using ok.2
  have fit := paid_sound (X := 0) (show 0 < scale n by unfold scale; omega) cap
    le_rfl (by omega) raw test
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl hk
  have sum := split_regular F
  omega

def test (n k h : ℕ) := direct n k h || (compact n k h && full n k h)

theorem of_test (w : Witness F n c B) (r : Second F c u Y) (low : 4 ≤ Y.card)
    (lt : Y.card < B.card) (room : 2*Y.card ≤ n) (hi : n ≤ 368)
    (lo : 6 ≤ B.card) (pass : test n Y.card B.card = true) : F.card ≤ szabo n := by
  simp only [test,Bool.or_eq_true,Bool.and_eq_true] at pass
  rcases pass with p|⟨small,other⟩
  · exact of_direct w r low lt room hi lo p
  by_cases wide : WorstPoint.Gram.Wide F n Y.card
  · exact of_full w r low lt.le lo room hi wide other
  exact of_compact w r low lt room hi lo wide small

end
end Conjectures.Erdos272.Middle.SmallBridgeLow
