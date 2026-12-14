module

public import Conjectures.Erdos272.DawnGap

/-! Conditional count of labels from the two intersecting Ferrers rectangles. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


set_option maxRecDepth 12000
namespace ShortBound.AtollReach
open Holes
variable {n L y m x e z lo hi Δ : ℕ} {A : Family} {a : ℤ}

def charge (Δ lo hi z : ℕ) :=
  if hi < z then z+3334+up (4*Δ*unit-lo*(2*unit-lo)) (4*(z-hi))
  else unit

theorem benefit (h : Atlas n A a) (hy : y ≤ L) (hx : (exterior n A).card ≤ y) :
    ((Holes.allowed n A L).card-y)*(y-(exterior n A).card) ≤ (Holes.holes A).card := by
  let S := Holes.allowed n A L ∩ region A
  let x := (exterior n A).card
  have ht (z : ℤ) (hz : z ∈ S) : y-x ≤ (degreeSet A z).card := by
    have hh := (mem_allowed.mp (mem_inter.mp hz).1).2.trans (Holes.miss n A z)
    exact Nat.sub_le_iff_le_add.mpr (hy.trans hh)
  have hh : (Holes.allowed n A L).card ≤ S.card+x := by
    apply count_union
    intro z hz
    by_cases he : z ∈ region A
    · exact .inl (mem_inter.mpr ⟨hz,he⟩)
    exact .inr (mem_sdiff.mpr ⟨(mem_allowed.mp hz).1,he⟩)
  have hu := (h.rectangles inter_subset_right ht).1
  by_cases he : (Holes.allowed n A L).card ≤ y
  · rw [Nat.sub_eq_zero_of_le he,zero_mul]; exact Nat.zero_le _
  change x ≤ y at hx
  have hz : (Holes.allowed n A L).card-y+(y-x) ≤ S.card := by omega
  have hl := Nat.mul_le_mul_right (y-x) hz
  rw [add_mul,← sq] at hl
  exact Nat.le_of_add_le_add_right (hl.trans hu)

theorem occupied (hn : 0 < n) (hl : lo*n ≤ x*unit) (ht : x ≤ n)
    (hd : (4*m+x*(2*n-x))*unit ≤ 4*Δ*n^2) :
    4*m*unit^2 ≤ (4*Δ*unit-lo*(2*unit-lo))*n^2 := by
  have hh : lo ≤ unit := Nat.le_of_mul_le_mul_right
    (hl.trans ((Nat.mul_le_mul_right unit ht).trans_eq (mul_comm ..))) hn
  rw [Nat.sub_mul]
  apply Nat.le_sub_of_add_le
  have he : lo*(2*unit-lo)*n^2 ≤ x*(2*n-x)*unit^2 := by
    have hw := Nat.mul_le_mul_right unit ht
    zify [show lo ≤ 2*unit by omega,show x ≤ 2*n by omega] at hl hw ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl)
      (sub_nonneg.mpr (show (x:ℤ)*unit+(lo:ℤ)*n ≤ 2*(n:ℤ)*unit by linarith only [hl,hw]))]
  nlinarith only [he,Nat.mul_le_mul_right unit hd]

theorem cap (hn : 0 < n) (hz : hi < z) (hx : x*unit ≤ hi*n) (hy : z*n ≤ y*unit)
    (hs : (e-y)*(y-x) ≤ m) (hd : 4*m*unit^2 ≤ L*n^2) :
    (e-y)*unit ≤ up L (4*(z-hi))*n := by
  have hy' : (z-hi)*n ≤ (y-x)*unit := by
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  have hh := up_ge (a:=L) (show 0 < 4*(z-hi) by omega)
  apply mul_cancel (show 0 < 4*(z-hi)*n from Nat.mul_pos (by omega) hn)
  nlinarith only [hd,Nat.mul_le_mul_right (4*unit^2) hs,
    Nat.mul_le_mul_right (4*(e-y)*unit) hy',Nat.mul_le_mul_right (n^2) hh]

theorem thin (h : Atlas n A a) (hn : 300 ≤ n) (hb : Pine.Band n A lo hi)
    (hz : z*n ≤ L*unit) (hu : deficit n A*unit ≤ 4*Δ*n^2) :
    (Holes.allowed n A L).card*unit ≤ charge Δ lo hi z*n := by
  unfold charge
  split
  case isFalse =>
    exact (Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans_eq (card_board n))).trans_eq
      (mul_comm ..)
  next hc =>
    let y := up (z*n) unit
    have hy : y ≤ L := by unfold y up unit at *; omega
    have hl : z*n ≤ y*unit := up_ge unit_pos
    have hy' : y*unit ≤ (z+3334)*n := by
      have hh : y*unit ≤ z*n+unit-1 := Nat.div_mul_le_self .. 
      rw [add_mul]
      exact hh.trans ((Nat.sub_le _ _).trans
        (Nat.add_le_add_left (by unfold unit; omega : unit ≤ 3334*n) _))
    have he : (exterior n A).card ≤ y :=
      Nat.le_of_mul_le_mul_right (hb.high.trans ((Nat.mul_le_mul_right n hc.le).trans hl)) unit_pos
    have hm := occupied (by omega : 0 < n) hb.low (by have := h.cut; omega)
      ((Nat.mul_le_mul_right unit h.space).trans hu)
    have hq := cap (by omega : 0 < n) hc hb.high hl (benefit h hy he) hm
    have hs : (Holes.allowed n A L).card ≤ y+((Holes.allowed n A L).card-y) := by omega
    rw [add_mul _ (up _ _) n]
    exact (Nat.mul_le_mul_right unit hs).trans (by rw [add_mul]; exact Nat.add_le_add hy' hq)

end ShortBound.AtollReach
end
end Conjectures.Erdos272
