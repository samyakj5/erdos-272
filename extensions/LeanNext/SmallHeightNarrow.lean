module

public import LeanNext.SmallHeightShort
public import LeanNext.SmallHeightJoint

/-! If the wide alternative fails then all members have size at
least k, and the regular cutoff can be raised after reserving at most
two short progressions through each point of the first witness. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint Holes ShortBound CoverGraph
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n : ℕ} {B Y : Block} {c u : ℤ}

def narrowRoot (n h : ℕ) := h*(2*n+7)+48-h^2

theorem no_short_root (w : Witness F n c B) (hi : n ≤ 368)
    (large : ∀ S ∈ F, 6 ≤ S.card) :
    4*(crooked (through F c)).card ≤ narrowRoot n B.card +
      3*deficit n (ordinary F) := by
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
  have cost := root_clip data c
  have area := hp.atlas.space
  have cut := hp.atlas.cut
  have bill := Nat.mul_le_mul_right (exterior n (ordinary F)).card
    (show 4*(n/4) ≤ 2*n-(exterior n (ordinary F)).card by omega)
  rw [mul_comm (2*n-(exterior n (ordinary F)).card)] at bill
  rw [show 4*(n/4)*(exterior n (ordinary F)).card =
      2*(2*(n/4)*(exterior n (ordinary F)).card) by ring] at bill
  change 4*G.card ≤ _
  unfold narrowRoot
  omega

def narrowBase (n k h : ℕ) := WorstPoint.Gram.base n (k+1)+8*h+4

def narrowTest (n k h : ℕ) :=
  scalar n (h-5) (k-1-2) (n/(h-2))
    (narrowBase n k h+4*(pairs (n-1)-pairs (n-1-h)))
    (secondPrice n (k-1)) (4*(pairs n+1+(n-1)/4)) (steps (k-1) (k-1) (n-1)) ||
  (decide (k = 6) && mix n (h-5) (n/(h-2)) (narrowBase n 6 h)
    (pairs (n-1)-pairs (n-1-h)) (secondPrice n 5) (narrowRoot n h)
    (4*(pairs n+1+(n-1)/4)) (steps 5 5 (n-1)))

set_option maxHeartbeats 1200000 in
theorem of_narrow (w : Witness F n c B) (r : Second F c u Y)
    (low : 4 ≤ Y.card) (lt : Y.card < B.card) (lo : 6 ≤ B.card)
    (room : 2*Y.card ≤ n) (hi : n ≤ 368)
    (notwide : ¬WorstPoint.Gram.Wide F n Y.card)
    (ok : narrowTest n Y.card B.card = true) : F.card ≤ szabo n := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := short_cap w r lt low room notwide
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  have plain : (crooked (through F c)).card ≤ (n-1).choose 2 - (n-1-B.card).choose 2 := by omega
  have bound := HighAvoid.avoiders w r
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [← eq,HighAvoid.allowance,HighAvoid.width,ite_eq_left lt] at bound
  obtain ⟨p,data⟩ := w.data
  have space := data.atlas.space
  have cut := data.atlas.cut
  have area : (exterior n (ordinary F)).card*(2*n-(exterior n (ordinary F)).card) ≤
      deficit n (ordinary F) := by omega
  have bill := weighted_away w r lt room hi lo
  have family := w.divide
  simp only [narrowTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with first | ⟨six,second⟩
  · have test : scalar n (B.card-5) (Y.card-1-2) (n/(B.card-2))
        (narrowBase n Y.card B.card+4*((n-1).choose 2-(n-1-B.card).choose 2))
        (secondPrice n (Y.card-1)) (4*szabo n)
        (HighAvoid.layers (Y.card-1) (Y.card-1) (n-1)) = true := by
      simpa only [pairs,szabo,base,Nat.choose_two_right,steps_eq] using first
    have paid := scalar_sound (by omega : 0 < n) (by omega : 0 < B.card-5)
      bound (by omega) area bill test
    unfold narrowBase at paid
    omega
  have test : mix n (B.card-5) (n/(B.card-2)) (narrowBase n 6 B.card)
      ((n-1).choose 2-(n-1-B.card).choose 2) (secondPrice n 5) (narrowRoot n B.card)
      (4*szabo n) (HighAvoid.layers 5 5 (n-1)) = true := by
    simpa only [pairs,szabo,base,Nat.choose_two_right,steps_eq] using second
  have large := ((WorstPoint.Gram.split w r low room).resolve_left notwide).large
  rw [six] at large bound bill reg
  have root := no_short_root w hi large
  have paid := mix_sound (by omega : 0 < n) (by omega : 0 < B.card-5)
    bound (by omega) area plain root bill test
  unfold narrowBase at paid
  omega

end
end Conjectures.Erdos272.Middle.SmallHeight
