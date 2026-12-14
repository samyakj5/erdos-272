module

public import Conjectures.Erdos272.ReduceClippedPrivate

/-! Exterior points beyond the finest progression through the prescribed pair. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

theorem extension_point (hs : joins S x y d)
    (hpure : ∀ e, joins S x y e → d ∣ e) (hn : ¬ joins S x z d) (hw : Spans S x y z) :
    ∃ r p b, Outer S x y r p b ∧ Touch S x y z r ∧ (if b then y < z else z < x) := by
  obtain ⟨P,hP,⟨e,hl⟩,hx,hy,hz⟩ := hw
  have ht : ∃ r, Touch S x y z r := ⟨e,P,hP,hl,hx,hy,hz⟩
  let r := Nat.find ht
  have hmin : ∀ e, Touch S x y z e → r ≤ e := fun _ => Nat.find_min' ht
  have hz : Touch S x y z r := Nat.find_spec ht
  have hrd := hpure r hz.join
  have hr0 := join_pos hz.join
  have hr1 : r/d ≠ 1 := by
    intro h
    have eq : r = d := by rw [← Nat.mul_div_cancel' hrd, h, mul_one]
    exact hn (eq ▸ hz.last)
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hr1
  have hp' : p ∈ r.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,dvd_trans hpd (Nat.div_dvd_of_dvd hrd),hr0.ne'⟩
  have hpr := Nat.dvd_of_mem_primeFactors hp'
  have hdv : d ∣ r/p := by
    apply Nat.dvd_div_of_mul_dvd
    rw [mul_comm]
    exact Nat.mul_dvd_of_dvd_div hrd hpd
  have hpos : 0 < r/p := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hpr) hr0
  have hj := subray hs hdv (dvd_trans (Nat.div_dvd_of_dvd hpr) hz.join.dvd) hpos
  have hzout : z < x ∨ y < z := by
    by_contra! h
    obtain ⟨P, hP, hl, h1, h2⟩ := hs
    have hz' := hl.fills h1 h2 h.1 h.2
      (dvd_trans (Int.natCast_dvd_natCast.mpr hrd) hz.dvd)
    exact hn ⟨P,hP,hl,h1,hz'⟩
  rcases hzout with h|h
  · exact ⟨r,p,false,⟨hz.join.dvd,hp',hj,z,h,hz,hmin⟩,hz,h⟩
  · exact ⟨r,p,true,⟨hz.join.dvd,hp',hj,z,h,hz,hmin⟩,hz,h⟩

theorem Outer.order (a : Outer S x y r p b) (hs : S ∈ G) (hxy : x < y) :
    ∃ u ∈ orders G x y, p ∈ u.primeFactors ∧ (y-x).natAbs/u*p = r := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  have hm := (mem_filter.mp (a.index hs hxy)).2
  have hp := Nat.prime_of_mem_primeFactors a.prime
  have hv := Nat.dvd_of_mem_primeFactors a.prime
  have hu : 1 < (g/r)*p := order_lt hm
  refine ⟨(g/r)*p,hm,Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left ..,by omega⟩,?_⟩
  change g/(g/r*p)*p = r
  rw [← Nat.div_div_eq_div_mul,Nat.div_div_self a.dv hg,Nat.div_mul_cancel hv]

def spanRoom (n : ℕ) (x y : ℤ) (b : Bool) := if b then ((n:ℤ)-y).toNat else (x-1).toNat

def arm (n : ℕ) (x y : ℤ) (r : ℕ) (b : Bool) : Block :=
  (Icc 1 (spanRoom n x y b/r)).image fun i => mark x y (r*i) b

theorem arm_card (n : ℕ) (x y : ℤ) (r : ℕ) (b : Bool) :
    (arm n x y r b).card ≤ spanRoom n x y b/r :=
  card_image_le.trans_eq (by rw [Nat.card_Icc,Nat.add_sub_cancel])

theorem Touch.arm_mem (ht : Touch S x y z r) (hz : z ∈ board n)
    (h : if b then y < z else z < x) : z ∈ arm n x y r b := by
  have hr := join_pos ht.join
  obtain ⟨hz1,hz2⟩ := mem_board.mp hz
  cases b
  · have h' : z < x := h
    obtain ⟨i,hi⟩ := Int.natCast_dvd.mp ht.dvd
    have he : r*i ≤ (x-1).toNat := by omega
    have hi0 : 0 < i := by
      by_contra! h0
      rw [show i=0 by omega,mul_zero] at hi
      omega
    refine mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi0,(Nat.le_div_iff_mul_le hr).mpr ?_⟩,?_⟩
    · rw [Nat.mul_comm]; exact he
    simp only [mark,Bool.false_eq_true,↓reduceIte]
    omega
  · have h' : y < z := h
    obtain ⟨P,_,hl,_,hy,hz⟩ := ht
    obtain ⟨i,hi⟩ := Int.natCast_dvd.mp (hl.divides hy hz)
    have he : r*i ≤ ((n:ℤ)-y).toNat := by omega
    have hi0 : 0 < i := by
      by_contra! h0
      rw [show i=0 by omega,mul_zero] at hi
      omega
    refine mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi0,(Nat.le_div_iff_mul_le hr).mpr ?_⟩,?_⟩
    · rw [Nat.mul_comm]; exact he
    simp only [mark,↓reduceIte]
    omega


end PairRay


end
end Conjectures.Erdos272
