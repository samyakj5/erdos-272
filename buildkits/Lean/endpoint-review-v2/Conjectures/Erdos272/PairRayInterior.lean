module

public import Conjectures.Erdos272.PairRayBudget

/-! Interior points with a given reduced denominator. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z t : ℤ} {d e g r p q u v : ℕ} {S T U P Q : Block} {F G : Family}

variable {B : Block}

def interior (B : Block) (x y : ℤ) := B.filter fun z => x < z ∧ z < y

def points (x y : ℤ) (u : ℕ) : Block :=
  ((range u).filter u.Coprime).image fun i => x + (((y-x).natAbs/u * i : ℕ) : ℤ)

theorem gap_pos (hxy : x < y) (h : u ∈ orders F x y) : 0 < (y-x).natAbs/u :=
  Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (order_dvd h)) (by omega)

theorem points_card (hxy : x < y) (h : u ∈ orders F x y) :
    (points x y u).card = ((range u).filter u.Coprime).card := by
  apply card_image_of_injective
  intro i j he
  have he' := add_left_cancel he
  exact Nat.mul_left_cancel (gap_pos hxy h) (Int.ofNat_inj.mp he')

theorem points_sub (hxy : x < y) (hb : OffBoard F B x y) (hu : u ∈ orders F x y) :
    points x y u ⊆ interior B x y := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,hco⟩ := mem_filter.mp hi
  have hiu := mem_range.mp hi
  have hu1 := order_lt hu
  have hi0 : 0 < i := by
    by_contra! h
    have hzero : i = 0 := by omega
    rw [hzero,Nat.coprime_zero_right] at hco
    omega
  have hd := gap_pos hxy hu
  have hprod := Nat.mul_pos hd hi0
  have hlt := Nat.mul_lt_mul_of_pos_left hiu hd
  rw [Nat.div_mul_cancel (order_dvd hu)] at hlt
  obtain ⟨_,_,S,hS,P,hP,hl,hx,hy⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨hb S hS _ (hP (hl.fills hx hy (by omega) (by omega) ?_))
    (by omega) (by omega),by omega,by omega⟩
  rw [add_sub_cancel_left]
  exact Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)

theorem points_gcd (hu : u ∈ orders F x y) (hz : z ∈ points x y u) :
    Nat.gcd (y-x).natAbs (z-x).natAbs = (y-x).natAbs/u := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hc := (mem_filter.mp hi).2
  rw [add_sub_cancel_left, Int.natAbs_natCast]
  let d := (y-x).natAbs/u
  have he : (y-x).natAbs = d*u := (Nat.div_mul_cancel (order_dvd hu)).symm
  change Nat.gcd (y-x).natAbs (d*i) = d
  conv => lhs; arg 1; rw [he]
  rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]

theorem interior_count (hxy : x < y) (hb : OffBoard F B x y) :
    (∑ u ∈ orders F x y, ((range u).filter u.Coprime).card) ≤ (interior B x y).card := by
  refine le_trans ?_ (count_disjoint (points x y) (fun _ h => points_sub hxy hb h) ?_)
  · exact le_of_eq (sum_congr rfl (fun _ h => (points_card hxy h).symm))
  intro u hu v hv z hz hz'
  have he := (points_gcd hu hz).symm.trans (points_gcd hv hz')
  have hne : (y-x).natAbs ≠ 0 := by omega
  calc
    u = (y-x).natAbs / ((y-x).natAbs/u) := (Nat.div_div_self (order_dvd hu) hne).symm
    _ = (y-x).natAbs / ((y-x).natAbs/v) := by rw [he]
    _ = v := Nat.div_div_self (order_dvd hv) hne

theorem count_regions (B : Block) (hxy : x < y) :
    (interior B x y).card + (side B x y false).card + (side B x y true).card ≤ B.card := by
  have dis : Disjoint (interior B x y) (side B x y false) := by
    apply disjoint_left.mpr
    intro z hz ht
    exact ((mem_filter.mp hz).2.1).not_gt (mem_filter.mp ht).2
  have dis' : Disjoint (interior B x y ∪ side B x y false) (side B x y true) := by
    apply disjoint_left.mpr
    intro z hz ht
    have hk : y < z := (mem_filter.mp ht).2
    rcases mem_union.mp hz with h|h
    · exact hk.not_gt (mem_filter.mp h).2.2
    · have : z < x := (mem_filter.mp h).2
      omega
  rw [← card_union_of_disjoint dis, ← card_union_of_disjoint dis']
  exact card_le_card (union_subset (union_subset (filter_subset ..) (filter_subset ..))
    (filter_subset ..))

end PairRay

end
end Conjectures.Erdos272
