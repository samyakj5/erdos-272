module

public import LeanNext.SmallBridgeBoost
public import LeanNext.SmallHeightExtra

/-! The spare part J of the rooted budget remains visible on the wide
side. It incurs coefficient 400 in the required row count and one unit
in the clipping charge. The scalar test checks which coefficient wins. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgePlus
open Finset WorstPoint Holes
open scoped Classical
noncomputable section

variable {F : Family} {n h k b j a q P T R U E N M J D o : ℕ}
  {c x : ℤ} {W Y : Block}

def demand (n h : ℕ) :=
  4*(115*(n+(n-1)/4)+15*SmallHeight.pairs (n-1-h))+5*(n+1)^2

def fees (n h : ℕ) := 4*(SmallBridgeReserve.expense n h+36000)

def left (F : Family) (n h : ℕ) (c : ℤ) :=
  SmallHeight.firstPrice n h - (crooked (through F c)).card

theorem demands (w : Witness F n c W) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (hn : 220 ≤ n) (hu : n ≤ 299) (hm : 16 ≤ W.card) (hh : W.card ≤ 27)
    (bad : szabo n < F.card) :
    demand n W.card ≤ fees n W.card + 460*(gaps F c).card + 5*deficit n (ordinary F) ∧
    demand n W.card + 460*SmallHeight.firstPrice n W.card ≤
      fees n W.card + 460*(crooked F).card + 5*deficit n (ordinary F)
        + 400*left F n W.card c := by
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have charge := SmallBridgeFirst.estimate w hn hu hm hh
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have total := w.divide
  have num := base_decomp w.point
  rw [links_card w.point,card_board] at num
  obtain ⟨p,data⟩ := w.data
  have eq := data.atlas.eq
  have throughEq : through (crooked F) c = crooked (through F c) := by
    ext S
    simp only [mem_through,mem_crooked]
    tauto
  have avoidEq : avoids (crooked F) c = gaps F c := by
    ext S
    simp only [gaps,mem_avoids,mem_crooked]
    tauto
  have sum : (through (crooked F) c).card + (avoids (crooked F) c).card =
      (crooked F).card := card_filter_add_card_filter_not _
  rw [throughEq,avoidEq] at sum
  unfold SmallBridgeFirst.Charge at charge
  unfold szabo at bad
  unfold demand fees left SmallHeight.firstPrice SmallHeight.pairs
  rw [← Nat.choose_two_right]
  omega

def width (n P U R : ℕ) :=
  let V := P+4*U-R
  if 0 < 2*n-V/n then 2*n-V/(2*n-V/n) else 0

theorem width_sound (hn : 0 < n) (ho : o ≤ n) (area : o*(2*n-o) ≤ D)
    (bad : R+D < P+4*M) (cap : M ≤ U) :
    o*width n P U R ≤ D := by
  let V := P+4*U-R
  have small : D ≤ V := by unfold V; omega
  have on : o*n ≤ D :=
    (Nat.mul_le_mul_left o (show n ≤ 2*n-o by omega)).trans area
  have ov : o ≤ V/n := (Nat.le_div_iff_mul_le hn).mpr (on.trans small)
  change o*(if 0 < 2*n-V/n then 2*n-V/(2*n-V/n) else 0) ≤ D
  by_cases pos : 0 < 2*n-V/n
  · have cost : o*(2*n-V/n) ≤ V :=
      (Nat.mul_le_mul_left o (by omega : 2*n-V/n ≤ 2*n-o)).trans (area.trans small)
    have second := (Nat.le_div_iff_mul_le pos).mpr cost
    rw [ite_eq_left pos]
    exact (Nat.mul_le_mul_left o (show 2*n-V/(2*n-V/n) ≤ 2*n-o by omega)).trans area
  rw [ite_eq_right pos,mul_zero]
  exact Nat.zero_le _

def paid (wide : Bool) (n a b j P T R U E N : ℕ) :=
  let q := width n P U R
  let L := 4*q+8*a*j
  let t := a*q-L
  decide (0 < q ∧ L ≤ a*q ∧ (wide = false ∨ 400*t ≤ 240*a*q) ∧
    (120*L+5*t)*P + 120*a*q*(2*T+4*b*j)+t*E ≤ (120*L+5*t)*R+t*N)

set_option maxHeartbeats 4000000 in
theorem paid_sound {wide : Bool} (hn : 0 < n) (small : M ≤ U)
    (need : N ≤ E + 460*M + 5*D + 400*J) (zero : wide = false → J = 0)
    (ho : o ≤ n) (area : o*(2*n-o) ≤ D)
    (weight : a*(2*M)+a*J ≤ a*T+(2*D+4*a*j*o+2*b*a*j))
    (check : paid wide n a b j P T R U E N = true) : P+4*M ≤ R+D := by
  let q := width n P U R
  let L := 4*q+8*a*j
  let t := a*q-L
  have ok : 0 < q ∧ L ≤ a*q ∧ (wide = false ∨ 400*t ≤ 240*a*q) ∧
      (120*L+5*t)*P+120*a*q*(2*T+4*b*j)+t*E ≤
      (120*L+5*t)*R+t*N := of_decide_eq_true check
  obtain ⟨hq,slope,mode,final⟩ := ok
  by_contra! bad
  have oq : o*q ≤ D := width_sound hn ho area bad small
  have bill : a*q*(4*M)+2*a*q*J ≤ a*q*(2*T+4*b*j)+L*D := by
    unfold L
    linarith only [Nat.mul_le_mul_left (2*q) weight,Nat.mul_le_mul_left (8*a*j) oq]
  have rebate : 400*t*J ≤ 240*a*q*J := by
    rcases mode with h|h
    · rw [zero h,mul_zero,mul_zero]
    exact Nat.mul_le_mul_right J h
  have eq : t+L = a*q := Nat.sub_add_cancel slope
  have high := Nat.mul_le_mul_left t need
  have pos : 0 < 120*L+5*t := by unfold L; omega
  have fail := Nat.mul_lt_mul_of_pos_left bad pos
  linarith only [bill,high,fail,final,rebate,congrArg (fun i => i*M) eq]

end
end Conjectures.Erdos272.Middle.SmallBridgePlus
