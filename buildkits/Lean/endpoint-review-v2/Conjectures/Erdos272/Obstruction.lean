module

public import Conjectures.Erdos272.Triples

/-! An exception outside a longest progression forces a common prime obstruction to spanning. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {P Q : Block} {p : ℕ}

def modulus (P : Block) (d : ℕ) (z : ℤ) := Int.gcd (d:ℤ) (z-lo P)

theorem Line.mod_at (h : Line P d) (hx : x ∈ P) (z : ℤ) :
    modulus P d z = Int.gcd (d:ℤ) (z-x) := by
  obtain ⟨a,ha⟩ := h.divides (lo_mem h.ne) hx
  unfold modulus
  rw [show z-lo P = z-x+a*d by nlinarith,Int.gcd_add_mul_right_right]

def hitPrime (P : Block) (d : ℕ) (z : ℤ) (p : ℕ) (u : ℤ) : Prop :=
  ((modulus P d z : ℤ)*p) ∣ z-u

instance (P : Block) (d : ℕ) (z : ℤ) (p : ℕ) (u : ℤ) :
    Decidable (hitPrime P d z p u) := by unfold hitPrime; infer_instance

theorem hit_separation (hp : Line P d) (hx : x ∈ P) (hy : y ∈ P)
    (h1 : hitPrime P d z p x) (h2 : hitPrime P d z p y) :
    ((d*p:ℕ):ℤ) ∣ y-x := by
  unfold hitPrime at h1 h2
  set g := modulus P d z
  have hg := hp.mod_at hx z
  have hg' : (g:ℤ) ≠ 0 := by
    have := Int.gcd_pos_of_ne_zero_left (z-x) (show (d:ℤ) ≠ 0 by have := hp.pos; omega)
    omega
  obtain ⟨j,hj⟩ := hp.divides hx hy
  rw [Nat.cast_mul,hj]
  apply mul_dvd_mul_left
  apply Int.dvd_of_mul_dvd_mul_left hg'
  have h3 : (g:ℤ)*p ∣ (d:ℤ)*j := by rw [← hj]; simpa using dvd_sub h1 h2
  have ha := dvd_mul_of_dvd_left h3 (Int.gcdA (d:ℤ) (z-x))
  have hb := dvd_mul_of_dvd_left h1 (Int.gcdB (d:ℤ) (z-x) * j)
  have he : (g:ℤ) = (d:ℤ)*Int.gcdA (d:ℤ) (z-x) + (z-x)*Int.gcdB (d:ℤ) (z-x) := by
    rw [show g = _ from hg]; exact Int.gcd_eq_gcd_ab ..
  convert dvd_add ha hb using 1
  rw [he]
  ring

theorem hit_small (hp : Line P d) (hx : x ∈ P) (hy : y ∈ P) (hlt : x < y)
    (h1 : hitPrime P d z p x) (h2 : hitPrime P d z p y) : p < P.card := by
  have hh := Int.le_of_dvd (sub_pos.mpr hlt) (hit_separation hp hx hy h1 h2)
  rw [Nat.cast_mul,mul_comm] at hh
  have he := (mul_le_mul_iff_left₀ (show (0:ℤ) < d by have := hp.pos; omega)).mp
    (hh.trans (hp.width_ge hx hy))
  omega

theorem hit_of_nondivisor (hp : Line P d) (hx : x ∈ P) (hy : y ∈ P) (hlt : x < y)
    (hxz : (e:ℤ) ∣ z-x) (hyz : (e:ℤ) ∣ z-y) (hd : ¬e ∣ d) :
    ∃ p ∈ sieve P.card, hitPrime P d z p x ∧ hitPrime P d z p y := by
  let g := modulus P d z
  let k := Int.gcd (z-x) (z-y)
  have hgx : (g:ℤ) ∣ z-x := by rw [show g = _ from hp.mod_at hx z]; exact Int.gcd_dvd_right .. 
  have hgy : (g:ℤ) ∣ z-y := by rw [show g = _ from hp.mod_at hy z]; exact Int.gcd_dvd_right ..
  have hgk : g ∣ k := Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hgx hgy)
  have hek : e ∣ k := Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hxz hyz)
  have hgd : g ∣ d := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..)
  obtain ⟨j,hj⟩ := hgk
  have hj' : j ≠ 1 := by
    intro he
    rw [he,mul_one] at hj
    exact hd (dvd_trans hek (hj.symm ▸ hgd))
  obtain ⟨p,pp,pj⟩ := Nat.exists_prime_and_dvd hj'
  have hpk : (g:ℤ)*p ∣ (k:ℤ) := by
    rw [← Nat.cast_mul,Int.natCast_dvd_natCast,hj]
    exact mul_dvd_mul_left g pj
  have h1 : hitPrime P d z p x := dvd_trans hpk (Int.gcd_dvd_left ..)
  have h2 : hitPrime P d z p y := dvd_trans hpk (Int.gcd_dvd_right ..)
  exact ⟨p,prime_sieve pp (hit_small hp hx hy hlt h1 h2).le,h1,h2⟩

theorem Longest.hit (h : Longest S P) (hp : Line P d) (hx : x ∈ P) (hy : y ∈ P)
    (hz : z ∉ P) (hlt : x < y) (hwide : hi P - lo P < 2*(y-x))
    (ha : Spans S z x y) :
    ∃ p ∈ sieve P.card, hitPrime P d z p x ∧ hitPrime P d z p y := by
  obtain ⟨Q,hq,⟨e,he⟩,hz',hx',hy'⟩ := ha
  apply hit_of_nondivisor hp hx hy hlt (he.divides hx' hz') (he.divides hy' hz')
  intro hd
  by_cases heq : e = d
  · subst e; exact hz (h.no_extend hp he hq hx hx' hz')
  have h2 : 2*e ≤ d := by
    obtain ⟨u,hu⟩ := hd
    have := hp.pos
    have hv : 2 ≤ u := by
      by_contra! hh
      rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl
      · rw [mul_zero] at hu; omega
      rw [mul_one] at hu
      exact heq hu.symm
    exact (Nat.mul_le_mul_right e hv).trans (by rw [mul_comm,← hu])
  have hm := h.longest hq he.ap
  have h1 := he.width_ge hx' hy'
  rw [hp.width] at hwide
  have hh : ((Q.card:ℤ)-1)*(2*e) ≤ ((P.card:ℤ)-1)*d := by
    have := card_pos.mpr he.ne
    exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
  linarith

end
end Conjectures.Erdos272
