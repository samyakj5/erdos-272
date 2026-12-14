module

public import Conjectures.Erdos272.DescentArmExcess

/-! Assign the exterior part of a clipped cost to marks with minimal extending step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
open scoped Classical
open ShortBound
variable {x y z : ℤ} {n m t d u v p q g r : ℕ} {S T W : Block} {F G : Family} {b : Bool}

theorem precise (hs : joins S x y d)
    (hpure : ∀ e, joins S x y e → d ∣ e) (hn : ¬ joins S x z d) (hw : Spans S x y z) :
    ∃ r p b, Outer S x y r p b ∧ Touch S x y z r ∧ (if b then y < z else z < x) ∧ (∀ e, Touch S x y z e → r ≤ e) := by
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
  · exact ⟨r,p,false,⟨hz.join.dvd,hp',hj,z,h,hz,hmin⟩,hz,h,hmin⟩
  · exact ⟨r,p,true,⟨hz.join.dvd,hp',hj,z,h,hz,hmin⟩,hz,h,hmin⟩


abbrev Slot := ℕ × ℕ

def slots (g : ℕ) : Finset Slot := g.divisors.biUnion fun u => u.primeFactors.image (u,·)

theorem mem_slots {i : Slot} : i ∈ slots g ↔ i.1 ∈ g.divisors ∧ i.2 ∈ i.1.primeFactors := by
  rcases i with ⟨u,p⟩
  simp [slots]

structure Mark (S : Block) (x y z : ℤ) (i : Slot) : Prop where
  carry : Touch S x y z ((y-x).natAbs/i.1*i.2)
  side : ∃ b, Outer S x y ((y-x).natAbs/i.1*i.2) i.2 b ∧ (if b then y < z else z < x)
  minimal : ∀ e, Touch S x y z e → (y-x).natAbs/i.1*i.2 ≤ e

structure Row (x y : ℤ) (t : ℕ) (S : Block) (w : Slot → Block) : Prop where
  step : ∀ i, ∀ z ∈ w i, Mark S x y z i
  cap : ∀ i, (w i).card ≤ t
  distinct : ∀ i j z, z ∈ w i → z ∈ w j → i=j
  pay : clipped t S ≤ (privateSet S x y).card +
    (∑ i ∈ slots (y-x).natAbs, (w i).card) + (if ∃ r, Hole S x y r then t else 0)

theorem build (hxy : x < y) (hs : S ∈ G) (hx : x ∈ S) (hy : y ∈ S) (t : ℕ) :
    ∃ w, Row x y t S w := by
  by_cases hh : ∃ r, Hole S x y r
  · refine ⟨fun _ => ∅, by simp, by simp, by simp, ?_⟩
    rw [ite_eq_left hh]
    exact (min_le_left ..).trans (Nat.le_add_left ..)
  obtain ⟨d,hd⟩ := leastJoin.exists_of_mem hx hy
  have hp : ∀ e, joins S x y e → d ∣ e :=
    fun e he => by_contra fun h => hh (hole_exists hxy hd he h)
  let P := reach S x y \ reachable S x d
  obtain ⟨W,hw,he⟩ := exists_subset_card_eq (show min t P.card ≤ P.card from min_le_right ..)
  have assign (z) (hz : z ∈ W) : ∃ i ∈ slots (y-x).natAbs, Mark S x y z i := by
    obtain ⟨hz',hn⟩ := mem_sdiff.mp (hw hz)
    obtain ⟨hzS,hsp⟩ := mem_filter.mp hz'
    obtain ⟨r,p,b,ha,ht,hb,hm⟩ := precise hd.1 hp
      (fun hu => hn (mem_filter.mpr ⟨hzS,hu⟩)) hsp
    obtain ⟨u,hu,hp,hr⟩ := ha.order hs hxy
    refine ⟨(u,p),mem_slots.mpr ⟨(mem_filter.mp hu).1,hp⟩,?_⟩
    subst r
    exact ⟨ht,⟨b,ha,hb⟩,hm⟩
  choose! tag htag hmark using assign
  let w := fun i => W.filter fun z => tag z=i
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i z hz
    obtain ⟨hz',rfl⟩ := mem_filter.mp hz
    exact hmark z hz'
  · exact fun _ => (card_filter_le ..).trans (he.le.trans (min_le_left ..))
  · exact fun _ _ _ hi hj => (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have hf : W.card ≤ ∑ i ∈ slots (y-x).natAbs, (w i).card := by
    apply count_cover
    exact fun z hz => ⟨tag z,htag z hz,mem_filter.mpr ⟨hz,rfl⟩⟩
  have ht : (S \ reachable S x d).card ≤ (privateSet S x y).card + P.card := by
    apply count_union
    intro z hz
    obtain ⟨hz,hu⟩ := mem_sdiff.mp hz
    by_cases hr : z ∈ reach S x y
    · exact .inr (mem_sdiff.mpr ⟨hr,hu⟩)
    exact .inl (mem_sdiff.mpr ⟨hz,hr⟩)
  have hi := reachable_max (core_longest ⟨_,hx⟩) (join_pos hd.1) hx
  have hc := core_card S
  rw [card_sdiff_of_subset (show reachable S x d ⊆ S from filter_subset ..)] at ht
  unfold clipped
  omega

end PairRay.Channel

end
end Conjectures.Erdos272
