module

public import LeanNext.SmallBridgeReserve
public import LeanNext.SmallHeightWeight
public import LeanNext.SmallHeightChecks

/-! The large-height reservation forces a lower bound on the number
of crooked avoiders in a counterexample. Substitute this into the
weighted count before eliminating the ordinary deficit. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridge
open Finset WorstPoint Holes CoverGraph
open SmallBridgeReserve (expense)
open SmallHeight (secondPrice steps steps_eq)
open scoped Classical
noncomputable section

variable {F : Family} {n k h a b j P T R U N A D o : ℕ} {c x : ℤ} {W Y : Block}

def minimum (n h : ℕ) :=
  115*(n+(n-1)/4)+15*SmallHeight.pairs (n-1-h)-expense n h

theorem minimum_le (w : Witness F n c W) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (hn : 220 ≤ n) (hu : n ≤ 299) (hm : 16 ≤ W.card) (bad : szabo n < F.card) :
    minimum n W.card ≤ 115*(gaps F c).card := by
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have charge := SmallBridgeReserve.estimate w hn hu hm
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have total := w.divide
  have num := base_decomp w.point
  rw [links_card w.point,card_board] at num
  unfold HighAvoid.Charge at charge
  unfold szabo at bad
  unfold minimum SmallHeight.pairs
  rw [← Nat.choose_two_right]
  omega

def paid (n a b j P T R U N : ℕ) : Bool :=
  let q := 2*n-(P+4*U-R)/n
  let L := 4*q+8*a*j
  decide (115*U < N ∨
    (0 < q ∧ L ≤ a*q ∧
      115*L*P+115*a*q*(2*T+4*b*j) ≤ 115*L*R+4*(a*q-L)*N))

set_option maxHeartbeats 2000000 in
theorem paid_sound (hn : 0 < n) (small : A ≤ U) (need : N ≤ 115*A)
    (ho : o ≤ n) (area : o*(2*n-o) ≤ D)
    (weight : a*(2*A) ≤ a*T+(2*D+4*a*j*o+2*b*a*j))
    (check : paid n a b j P T R U N = true) : P+4*A ≤ R+D := by
  let V := P+4*U-R
  let q := 2*n-V/n
  let L := 4*q+8*a*j
  have ok : 115*U < N ∨ (0 < q ∧ L ≤ a*q ∧
      115*L*P+115*a*q*(2*T+4*b*j) ≤ 115*L*R+4*(a*q-L)*N) := of_decide_eq_true check
  rcases ok with no|⟨hq,slope,final⟩
  · omega
  by_contra! bad
  have hv : D ≤ V := by unfold V; omega
  have on : o*n ≤ D :=
    (Nat.mul_le_mul_left o (show n ≤ 2*n-o by omega)).trans area
  have ov : o ≤ V/n := (Nat.le_div_iff_mul_le hn).mpr (on.trans hv)
  have oq : o*q ≤ D :=
    (Nat.mul_le_mul_left o (show q ≤ 2*n-o by unfold q; omega)).trans area
  have bill : a*q*(4*A) ≤ a*q*(2*T+4*b*j) + L*D := by
    unfold L
    linarith only [Nat.mul_le_mul_left (2*q) weight,Nat.mul_le_mul_left (8*a*j) oq]
  have pos : 0 < L := by unfold L; omega
  have eq : (a*q-L)+L = a*q := Nat.sub_add_cancel slope
  have high := Nat.mul_le_mul_left (4*(a*q-L)) need
  have fail := Nat.mul_lt_mul_of_pos_left bad pos
  linarith only [bill,high,fail,final,congrArg (fun i => i*A) eq]

def test (n k h : ℕ) :=
  paid n (h-5) (k-1-2) (n/(h-2))
    (regularCap n k+4*(1+(SmallHeight.pairs (n-1)-SmallHeight.pairs (n-1-h))))
    (secondPrice n (k-1)) (4*(SmallHeight.pairs n+1+(n-1)/4))
    (steps (k-1) (k-1) (n-1)) (minimum n h)

theorem bound (w : Witness F n c W) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (lt : Y.card < W.card) (room : 2*Y.card ≤ n) (hn : 220 ≤ n) (hu : n ≤ 299)
    (hm : 16 ≤ W.card) (pass : test n Y.card W.card = true) : F.card ≤ szabo n := by
  by_contra! bad
  have need := minimum_le w r low hn hu hm bad
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl lt.le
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
  have ok : paid n (W.card-5) (Y.card-1-2) (n/(W.card-2))
      (regularCap n Y.card+4*(1+((n-1).choose 2-(n-1-W.card).choose 2)))
      (secondPrice n (Y.card-1)) (4*szabo n)
      (HighAvoid.layers (Y.card-1) (Y.card-1) (n-1)) (minimum n W.card) = true := by
    simpa only [test,steps_eq,szabo,base,Nat.choose_two_right,SmallHeight.pairs] using pass
  have fit := paid_sound (by omega : 0 < n) price need (by omega) area bill ok
  have family := w.divide
  omega

end
end Conjectures.Erdos272.Middle.SmallBridge
