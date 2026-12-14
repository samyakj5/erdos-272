module

public import Conjectures.Erdos272.PairRayCount

/-! Counting missing rays and the excess of exterior extensions over one per side. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z t : ℤ} {d e g r p q u v : ℕ} {S T U P Q : Block} {F G : Family}

/-- The order u of an interior grid is the number of its gaps between x and y.
Keep all nontrivial orders actually represented in F. -/
def orders (F : Family) (x y : ℤ) : Finset ℕ :=
  (y-x).natAbs.divisors.filter fun u => 1 < u ∧ ∃ S ∈ F, joins S x y ((y-x).natAbs/u)

/-- Possible least prime factors removed from a missing order. -/
def charges (u : ℕ) : Finset ℕ :=
  (Icc 2 u.minFac).filter fun p => p.Prime ∧ ∃ q ∈ u.primeFactors, q ≠ p

/-- A lower order h may be extended to the represented order hp. -/
def extensions (D : Finset ℕ) (g h : ℕ) : Finset ℕ :=
  (g/h).primeFactors.filter fun p => h*p ∈ D

def levels (D : Finset ℕ) (g : ℕ) : Finset ℕ :=
  g.divisors.filter fun h => (extensions D g h).Nonempty

theorem order_dvd (h : u ∈ orders F x y) : u ∣ (y-x).natAbs :=
  Nat.dvd_of_mem_divisors (mem_filter.mp h).1

theorem order_lt (h : u ∈ orders F x y) : 1 < u := (mem_filter.mp h).2.1

theorem Hole.index (h : Hole S x y r) (hs : S ∈ F) (hxy : x < y) :
    ∃ u ∈ orders F x y, ∃ p ∈ charges u, r = (y-x).natAbs / (u*p) := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  let v := g/r
  have hw : 1 < v.primeFactors.card := h.many
  have hv : 1 < v := Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  let p := v.minFac
  have hp : p.Prime := Nat.minFac_prime hv.ne'
  have hpv : p ∣ v := Nat.minFac_dvd v
  have hpm : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpv,by omega⟩
  obtain ⟨q,hq,hqp⟩ : ∃ q ∈ v.primeFactors, q ≠ p := by
    obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp hw
    by_cases he : a = p
    · exact ⟨b,hb,he ▸ hn.symm⟩
    · exact ⟨a,ha,he⟩
  let u := v/p
  have hu : u*p = v := Nat.div_mul_cancel hpv
  have hu0 : u ≠ 0 := by
    intro he
    rw [he, zero_mul] at hu
    omega
  have hqu : q ∈ u.primeFactors := by
    have : q ∈ (u*p).primeFactors := hu.symm ▸ hq
    rw [Nat.primeFactors_mul hu0 hp.ne_zero,hp.primeFactors,mem_union,mem_singleton] at this
    exact this.resolve_right hqp
  have hu1 := Nat.nonempty_primeFactors.mp (show u.primeFactors.Nonempty from ⟨q,hqu⟩)
  have hum : u ∈ orders F x y := by
    have hd : r*p ∣ g := Nat.mul_dvd_of_dvd_div h.dv hpv
    have hu' : g/(r*p) = u := (Nat.div_div_eq_div_mul g r p).symm
    have hu'' : g/u = r*p := by rw [← hu', Nat.div_div_self hd hg]
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hg⟩,hu1,S,hs,?_⟩
    · exact dvd_trans (Nat.div_dvd_of_dvd hpv) (Nat.div_dvd_of_dvd h.dv)
    · change joins S x y (g/u)
      rw [hu'']
      exact h.present p hpm
  have hpu : p ≤ u.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime hu1.ne').two_le (dvd_trans (Nat.minFac_dvd u) (Nat.div_dvd_of_dvd hpv))
  refine ⟨u,hum,p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpu⟩,hp,q,hqu,hqp⟩,?_⟩
  rw [hu]
  exact (Nat.div_div_self h.dv hg).symm

theorem hole_count (hf : Good F) (hxy : x < y) :
    (F.filter (fun S => ∃ r, Hole S x y r)).card ≤
      ∑ u ∈ orders F x y, (charges u).card := by
  let D := orders F x y
  rw [← card_sigma (s := D) (σ := fun _ => ℕ) (t := charges)]
  apply count_cert (fun S c => Hole S x y ((y-x).natAbs/(c.1*c.2)))
  · intro S hs
    obtain ⟨hS,r,hr⟩ := mem_filter.mp hs
    obtain ⟨u,hu,p,hp,he⟩ := hr.index hS hxy
    exact ⟨⟨u,p⟩,mem_sigma.mpr ⟨hu,hp⟩,he ▸ hr⟩
  · intro S hs T ht a _ h1 h2
    exact Hole.unique hf (mem_filter.mp hs).1 (mem_filter.mp ht).1 hxy h1 h2

theorem Outer.index {b : Bool} (a : Outer S x y r p b) (hs : S ∈ F) (hxy : x < y) :
    p ∈ extensions (orders F x y) (y-x).natAbs ((y-x).natAbs / r) := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  have hr : g / (g/r) = r := Nat.div_div_self a.dv hg
  have hv := Nat.dvd_of_mem_primeFactors a.prime
  have h1 := Nat.prime_of_mem_primeFactors a.prime
  have h2 : 0 < g/r := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd a.dv) (by omega)
  have hu : 1 < (g/r)*p := lt_of_lt_of_le h1.one_lt (Nat.le_mul_of_pos_left p h2)
  have hd : (g/r)*p ∣ g := Nat.mul_dvd_of_dvd_div (Nat.div_dvd_of_dvd a.dv)
    (show p ∣ g/(g/r) by rw [hr]; exact hv)
  refine mem_filter.mpr ⟨?_,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hg⟩,hu,S,hs,?_⟩⟩
  · change p ∈ (g/(g/r)).primeFactors
    rw [hr]
    exact a.prime
  · change joins S x y (g/((g/r)*p))
    rw [← Nat.div_div_eq_div_mul,hr]
    exact a.inner

theorem extension_sum (D : Finset ℕ) (g : ℕ) :
    ∑ h ∈ levels D g, (extensions D g h).card ≤ ∑ u ∈ D, u.primeFactors.card := by
  rw [← card_sigma (s := levels D g) (σ := fun _ => ℕ) (t := extensions D g),
    ← card_sigma (s := D) (σ := fun _ => ℕ) (t := Nat.primeFactors)]
  refine count_inj (fun i => ⟨i.1*i.2, i.2⟩) ?_ ?_
  · rintro ⟨h,p⟩ hi
    obtain ⟨hh,hp⟩ := mem_sigma.mp hi
    obtain ⟨hp,hmem⟩ := mem_filter.mp hp
    have h1 : 0 < h := Nat.pos_of_mem_divisors (mem_filter.mp hh).1
    have h2 := Nat.prime_of_mem_primeFactors hp
    exact mem_sigma.mpr ⟨hmem,Nat.mem_primeFactors.mpr
      ⟨h2,dvd_mul_left _ _,(Nat.mul_pos h1 h2.pos).ne'⟩⟩
  · rintro ⟨h,p⟩ hi ⟨k,q⟩ _ he
    have hp : 0 < p :=
      Nat.pos_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hi).2).1
    have hpq : p = q := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) he
    subst q
    have hk : h*p = k*p := congrArg Sigma.fst he
    rw [Nat.eq_of_mul_eq_mul_right hp hk]

theorem extension_bound (hf : Good F) (hxy : x < y) {h : ℕ}
    (hh : h ∈ (y-x).natAbs.divisors) (b : Bool) :
    (exts F x y ((y-x).natAbs/h) b).card ≤
      (extensions (orders F x y) (y-x).natAbs h).card := by
  apply count_cert (fun S p => Outer S x y ((y-x).natAbs/h) p b)
  · intro S hs
    obtain ⟨hs,p,hp⟩ := mem_filter.mp hs
    have hc := hp.index hs hxy
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hh) (by omega)] at hc
    exact ⟨p,hc,hp⟩
  · intro S hs T ht p _ h1 h2
    exact Outer.unique hf (mem_filter.mp hs).1 (mem_filter.mp ht).1 hxy h1 h2

end PairRay

end
end Conjectures.Erdos272
