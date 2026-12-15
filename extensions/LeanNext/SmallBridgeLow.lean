module

public import LeanNext.SmallBridgeRoot

/-! Below height sixteen the ordinary grid supplies both a bound
on the deficit and a bound on the cost of the rooted rows. Use the
first when the slope is high and the second when it is low. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeLow
open Finset WorstPoint Holes CoverGraph
open SmallHeight (secondPrice steps steps_eq rootPrice)
open SevenBridge (scale rate overhead signed)
open scoped Classical
noncomputable section

variable {F : Family} {n S L P C T W U R D A X : ℕ} {B Y : Block} {c u : ℤ}

def paid (S L P C T W U R : ℕ) :=
  let V := P+4*C+4*U-R
  let t := S-L
  let e := L-S
  decide (17*S*(P+4*C+T)+17*e*V+10*t*W ≤ 17*S*R+40*t*C)

set_option maxHeartbeats 3000000 in
theorem paid_sound (pos : 0 < S) (small : A ≤ U) (plain : X ≤ C)
    (root : 40*X ≤ 10*W+17*D) (bill : S*(4*A) ≤ S*T+L*D)
    (pass : paid S L P C T W U R = true) : P+4*X+4*A ≤ R+D := by
  let V := P+4*C+4*U-R
  let t := S-L
  let e := L-S
  have test : 17*S*(P+4*C+T)+17*e*V+10*t*W ≤ 17*S*R+40*t*C :=
    of_decide_eq_true pass
  by_contra! bad
  have high : D ≤ V := by unfold V; omega
  have eq : S+e = L+t := by unfold e t; omega
  have ok : 40*t ≤ 68*S := by unfold t; omega
  have bound : 68*S*X+40*t*C ≤ 68*S*C+40*t*X := by
    have p := Nat.mul_le_mul_right (C-X) ok
    rw [Nat.mul_sub (40*t) C X,Nat.mul_sub (68*S) C X] at p
    have h := Nat.mul_le_mul_left (40*t) plain
    have g := Nat.mul_le_mul_left (68*S) plain
    omega
  have cost := Nat.mul_le_mul_left t root
  have top := Nat.mul_le_mul_left e high
  have fail := Nat.mul_lt_mul_of_pos_left bad (show 0 < 17*S by positivity)
  linarith only [cost,top,fail,bill,bound,test,congrArg (fun z => z*D) eq]

def first (n h : ℕ) := SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h)

def plainTest (n k h P W : ℕ) :=
  signed n h && paid (scale n) (rate n h) (P+4) (first n h)
    (2*secondPrice n (k-1)+overhead n h (k-1)) W
    (steps (k-1) (k-1) (n-1)) (4*(SmallHeight.pairs n+1+(n-1)/4))

theorem of_plain (w : Witness F n c B) (r : Second F c u Y) (low : 4 ≤ Y.card)
    (lt : Y.card < B.card) (room : 2*Y.card ≤ n) (hi : n ≤ 368)
    (lo : 6 ≤ B.card) (reg : 4*(regular F).card+deficit n (ordinary F) ≤ P)
    (root : 40*(crooked (through F c)).card ≤ 10*W+17*deficit n (ordinary F))
    (pass : plainTest n Y.card B.card P W = true) : F.card ≤ szabo n := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  have price := HighAvoid.avoiders w r
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [← eq,HighAvoid.allowance,HighAvoid.width,ite_eq_left lt] at price
  have bound : (crooked (through F c)).card ≤ (n-1).choose 2-(n-1-B.card).choose 2 := by omega
  simp only [plainTest,Bool.and_eq_true] at pass
  have bill := SmallBridgeColumns.away w r lt room hi lo pass.1
  have ok : paid (scale n) (rate n B.card) (P+4)
      ((n-1).choose 2-(n-1-B.card).choose 2)
      (2*secondPrice n (Y.card-1)+overhead n B.card (Y.card-1)) W
      (HighAvoid.layers (Y.card-1) (Y.card-1) (n-1)) (4*szabo n) = true := by
    simpa only [first,steps_eq,SmallHeight.pairs,szabo,base,Nat.choose_two_right] using pass.2
  have fit := paid_sound (show 0 < scale n by unfold scale; omega) price bound root bill ok
  have family := w.divide
  omega

def rootFee (n k h : ℕ) :=
  if k = 6 then rootPrice n h else 4*first n h

def direct (n k h : ℕ) := plainTest n k h (regularCap n k) (rootFee n k h)

theorem of_direct (w : Witness F n c B) (r : Second F c u Y) (low : 4 ≤ Y.card)
    (lt : Y.card < B.card) (room : 2*Y.card ≤ n) (hi : n ≤ 368)
    (lo : 6 ≤ B.card) (pass : direct n Y.card B.card = true) : F.card ≤ szabo n := by
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl lt.le
  refine of_plain w r low lt room hi lo reg ?_ pass
  unfold rootFee
  split
  next eq => exact SmallBridgeRoot.root_bound w r eq hi
  have := PairRay.rooted w.good w.inside w.point w.misses
  simp only [first,SmallHeight.pairs,Nat.choose_two_right] at *
  omega

end
end Conjectures.Erdos272.Middle.SmallBridgeLow
