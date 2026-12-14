module

public import Conjectures.Erdos272.PairRay

/-! Missing divisors and exterior extensions of pair progressions. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z t : ℤ} {d e g r p q u v : ℕ} {S T U P Q : Block} {F G : Family}

/-- A step missing from the ray diagram, with every prime multiple available. -/
structure Hole (S : Block) (x y : ℤ) (r : ℕ) : Prop where
  dv : r ∣ (y-x).natAbs
  many : 2 ≤ ((y-x).natAbs / r).primeFactors.card
  missing : ¬ joins S x y r
  present : ∀ p ∈ ((y-x).natAbs / r).primeFactors, joins S x y (r*p)

theorem off_factor (hg : 0 < g) (hr : r ∣ g) (hs : 0 < u) (hu : u ∣ r)
    (hd : u ∣ d) (hdg : d ∣ g) (hnd : ¬ d ∣ r) :
    ∃ p ∈ (g/r).primeFactors, p ∣ d/u := by
  have hh : ¬ (d/u).Coprime (g/r) := by
    intro hc
    obtain ⟨v, hv⟩ := hu
    have hk : d/u ∣ v * (g/r) := by
      apply (Nat.mul_dvd_mul_iff_left hs).mp
      rw [Nat.mul_div_cancel' hd, ← mul_assoc, ← hv, Nat.mul_div_cancel' hr]
      exact hdg
    apply hnd
    rw [hv, ← Nat.mul_div_cancel' hd]
    exact Nat.mul_dvd_mul_left _ (hc.dvd_of_dvd_mul_right hk)
  obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hpos := Nat.div_pos (Nat.le_of_dvd hg hr) (Nat.pos_of_dvd_of_pos hr hg)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp,h2,hpos.ne'⟩, h1⟩

theorem two_factors (hg : 0 < g) (hr : r ∣ g) (hu : Nat.gcd d e ∣ r)
    (hd : d ∣ g) (he : e ∣ g) (nd : ¬ d ∣ r) (ne : ¬ e ∣ r) :
    2 ≤ (g/r).primeFactors.card := by
  have hs := Nat.gcd_pos_of_pos_left e (Nat.pos_of_dvd_of_pos hd hg)
  obtain ⟨p,hp,h1⟩ := off_factor hg hr hs hu (Nat.gcd_dvd_left d e) hd nd
  obtain ⟨q,hq,h2⟩ := off_factor hg hr hs hu (Nat.gcd_dvd_right d e) he ne
  apply one_lt_card.mpr
  refine ⟨p,hp,q,hq,?_⟩
  rintro rfl
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,Nat.prime_of_mem_primeFactors hp,h1,h2⟩) (Nat.coprime_div_gcd_div_gcd hs)

theorem hole_exists (hxy : x < y) (hd : leastJoin S x y d) (he : joins S x y e)
    (hn : ¬ d ∣ e) : ∃ r, Hole S x y r := by
  let g := (y-x).natAbs
  have hg : 0 < g := by unfold g; omega
  have hdv : d ∣ g := hd.1.dvd
  have hev : e ∣ g := he.dvd
  let u := Nat.gcd d e
  have hu : u ∣ g := dvd_trans (Nat.gcd_dvd_left ..) hdv
  have hm : ¬ joins S x y u := by
    intro h
    have hd' := join_pos hd.1
    have h1 : u ≤ d := Nat.le_of_dvd hd' (Nat.gcd_dvd_left ..)
    have h2 := hd.2 u h
    exact hn ((le_antisymm h1 h2) ▸ (show u ∣ e from Nat.gcd_dvd_right ..))
  let M := g.divisors.filter fun r => u ∣ r ∧ ¬ joins S x y r
  have hu' : u ∈ M := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hu,hg.ne'⟩,dvd_refl _,hm⟩
  obtain ⟨r,hr,hmax⟩ := exists_max_image M id ⟨u,hu'⟩
  obtain ⟨hr',hur,hnr⟩ := mem_filter.mp hr
  have hr0 := Nat.pos_of_mem_divisors hr'
  have hr' := Nat.dvd_of_mem_divisors hr'
  refine ⟨r, hr', two_factors hg hr' hur hdv hev
    (fun k => hnr (subray hd.1 k hr' hr0)) (fun k => hnr (subray he k hr' hr0)), hnr, ?_⟩
  intro p hp
  obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  by_contra hb
  have hrp : r*p ∈ M := mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨Nat.mul_dvd_of_dvd_div hr' hpd,hg.ne'⟩, dvd_trans hur (dvd_mul_right _ _), hb⟩
  have he : r*p ≤ r := hmax _ hrp
  have hp' := hpp.one_lt
  nlinarith

theorem Hole.unique (hf : Good F) (hs : S ∈ F) (ht : T ∈ F) (hxy : x < y)
    (a : Hole S x y r) (b : Hole T x y r) : S = T := by
  by_contra ne
  obtain ⟨e,he⟩ := hf hs ht ne
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp a.many
  have hd := common_dvd hxy (a.present p hp) (b.present p hp) he
  have hd' := common_dvd hxy (a.present q hq) (b.present q hq) he
  have hc := Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq) |>.mpr hpq
  have hr : e ∣ r := by
    have := Nat.dvd_gcd hd hd'
    simpa [Nat.gcd_mul_left,hc.gcd_eq_one] using this
  obtain ⟨_,hs',_,hx,hy⟩ := a.present p hp
  obtain ⟨_,ht',_,hx',hy'⟩ := b.present p hp
  have hij : joins S x y e := ⟨_, inter_subset_left, he,
    mem_inter.mpr ⟨hs' hx,ht' hx'⟩, mem_inter.mpr ⟨hs' hy,ht' hy'⟩⟩
  exact a.missing (subray hij hr a.dv (Nat.pos_of_dvd_of_pos a.dv (by omega)))

/-- An exterior extension at step r, while r/p already joins x to y. -/
structure Outer (S : Block) (x y : ℤ) (r p : ℕ) (b : Bool) : Prop where
  dv : r ∣ (y-x).natAbs
  prime : p ∈ r.primeFactors
  inner : joins S x y (r/p)
  ext_pt : ∃ z, (if b then y < z else z < x) ∧ Touch S x y z r ∧
    ∀ e, Touch S x y z e → r ≤ e

theorem outer_exists (hx : x ∈ S) (hy : y ∈ S)
    (hs : joins S x y d) (hpure : ∀ e, joins S x y e → d ∣ e)
    (hbad : ¬ AP (reach S x y)) : ∃ r p b, Outer S x y r p b := by
  obtain ⟨z, hn, r, hz, hmin⟩ := bad_point hx hy hs hbad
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
  · exact ⟨r,p,false,hz.join.dvd,hp',hj,z,h,hz,hmin⟩
  · exact ⟨r,p,true,hz.join.dvd,hp',hj,z,h,hz,hmin⟩

theorem Outer.unique {b : Bool} (hf : Good F) (hs : S ∈ F) (ht : T ∈ F) (hxy : x < y)
    (a : Outer S x y r p b) (a' : Outer T x y r p b) : S = T := by
  by_contra ne
  obtain ⟨e, he⟩ := hf hs ht ne
  have hd := common_dvd hxy a.inner a'.inner he
  have hr : e < r := lt_of_le_of_lt (Nat.le_of_dvd (join_pos a.inner) hd)
    (Nat.div_lt_self (Nat.pos_of_dvd_of_pos a.dv (by omega))
      (Nat.prime_of_mem_primeFactors a.prime).one_lt)
  obtain ⟨_,hs',_,hx,hy⟩ := a.inner
  obtain ⟨_,ht',_,hx',hy'⟩ := a'.inner
  have hu : x ∈ S ∩ T := mem_inter.mpr ⟨hs' hx, ht' hx'⟩
  have hv : y ∈ S ∩ T := mem_inter.mpr ⟨hs' hy, ht' hy'⟩
  obtain ⟨z,hz,az,mz⟩ := a.ext_pt
  obtain ⟨t,ht,at',mt⟩ := a'.ext_pt
  have hh : (min x t ≤ z ∧ z ≤ max x t) ∨ (min x z ≤ t ∧ t ≤ max x z) := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz ht <;> omega
  rcases hh with h|h
  · have hz' : z ∈ S ∩ T := mem_inter.mpr ⟨az.between az.dvd (by omega) (by omega),
      at'.between az.dvd h.1 h.2⟩
    exact hr.not_ge (mz e ⟨_,inter_subset_left,he,hu,hv,hz'⟩)
  · have ht' : t ∈ S ∩ T := mem_inter.mpr ⟨az.between at'.dvd h.1 h.2,
      at'.between at'.dvd (by omega) (by omega)⟩
    exact hr.not_ge (mt e ⟨_,inter_subset_right,he,hu,hv,ht'⟩)

/-- Each bad pair union has one of two certificates. -/
theorem certificates (hxy : x < y) (hx : x ∈ S) (hy : y ∈ S) (hbad : ¬ AP (reach S x y)) :
    (∃ r, Hole S x y r) ∨ (∃ r p b, Outer S x y r p b) := by
  obtain ⟨d,hd⟩ := leastJoin.exists_of_mem hx hy
  by_cases h : ∀ e, joins S x y e → d ∣ e
  · exact Or.inr (outer_exists hx hy hd.1 h hbad)
  push Not at h
  obtain ⟨e,he,hn⟩ := h
  exact Or.inl (hole_exists hxy hd he hn)

end PairRay

end
end Conjectures.Erdos272
