module

public import Conjectures.Erdos272.DescentRankToll

/-! A large prime dividing a mark requires more occupied positions. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.RankPrime
open scoped Classical
open PairRay.Rank (rank between join_term)
variable {n i j k r p q d : ℕ} {x y : ℤ} {S : Block}

def ray (x : ℤ) (d j : ℕ) : Block :=
  (Icc 1 j).image (fun i => x+(↑(i*d):ℤ))

theorem ray_size (x : ℤ) (j : ℕ) (hd : 0 < d) : (ray x d j).card = j := by
  have hi : Function.Injective (fun i : ℕ => x+(↑(i*d):ℤ)) := by
    intro i h he
    have ha := add_left_cancel he
    exact Nat.eq_of_mul_eq_mul_right hd (Int.ofNat_inj.mp ha)
  rw [ray,card_image_of_injective _ hi,Nat.card_Icc]
  omega

theorem ray_sub (hxy : x < y) (h : joins S x y d) (hh : j*d ≤ (y-x).natAbs) :
    ray x d j ⊆ insert y (between S x y) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,hj⟩ := mem_Icc.mp hi
  have hm := (Nat.mul_le_mul_right d hj).trans hh
  have ht := Nat.mul_pos hi (join_pos h)
  have hs := join_term h (dvd_mul_left ..) hm hxy
  rw [mem_insert,between,mem_inter,mem_Ioo]
  by_cases he : x+(↑(i*d):ℤ) = y
  · exact .inl he
  exact .inr ⟨hs,by omega⟩

theorem ray_disjoint (x : ℤ) (j : ℕ) (hr : 0 < r) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    Disjoint (ray x (r*p) j) (ray x (r*q) (p-1)) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  obtain ⟨l,hl,he⟩ := mem_image.mp hz'
  obtain ⟨hl,hl'⟩ := mem_Icc.mp hl
  have h1 : l*(r*q) = i*(r*p) := Int.ofNat_inj.mp (add_left_cancel he)
  have h2 : l*q = i*p := by
    apply Nat.eq_of_mul_eq_mul_left hr
    linarith only [h1]
  have h3 : p ∣ l*q := by rw [h2]; exact dvd_mul_left ..
  have h4 : ¬ p ∣ q := fun hh => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hh)
  have := Nat.le_of_dvd hl ((hp.dvd_mul.mp h3).resolve_right h4)
  omega

theorem order_prime (hxy : x < y) (hr : 0 < r) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (ha : joins S x y (r*p)) (hb : joins S x y (r*q)) :
    (y-x).natAbs/(r*p) + (p-1) ≤ rank S x y := by
  let j := (y-x).natAbs/(r*p)
  have h1 : j*(r*p) = (y-x).natAbs := Nat.div_mul_cancel ha.dvd
  have hh := Nat.mul_pos hr hq.pos
  have h2 : p ∣ (y-x).natAbs/(r*q) := by
    let l := (y-x).natAbs/(r*q)
    have h3 : l*(r*q) = (y-x).natAbs := Nat.div_mul_cancel hb.dvd
    have h4 : l*q = j*p := by
      apply Nat.eq_of_mul_eq_mul_left hr
      linarith only [h1,h3]
    have h5 : p ∣ l*q := by rw [h4]; exact dvd_mul_left ..
    exact (hp.dvd_mul.mp h5).resolve_right (fun he => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp he))
  have h3 := Nat.div_pos (Nat.le_of_dvd (show 0 < (y-x).natAbs by omega) hb.dvd) hh
  have h4 := Nat.le_of_dvd h3 h2
  have h5 := (Nat.le_div_iff_mul_le hh).mp (show p-1 ≤ (y-x).natAbs/(r*q) by omega)
  have ha' := ray_sub hxy ha h1.le
  have hb' := ray_sub hxy hb h5
  have hu := (card_le_card (union_subset ha' hb')).trans (card_insert_le ..)
  rw [card_union_of_disjoint (ray_disjoint x j hr hp hq hne),ray_size _ _ (join_pos ha),
    ray_size _ _ (join_pos hb)] at hu
  exact hu

theorem order_outer (hxy : x < y) {b : Bool} (h : Outer S x y r p b) :
    (y-x).natAbs/r*p ≤ rank S x y := by
  have hh := join_pos h.inner
  have hd := Nat.dvd_of_mem_primeFactors h.prime
  have h1 : (y-x).natAbs/r*p*(r/p) = (y-x).natAbs := by
    rw [mul_assoc,Nat.mul_div_cancel' hd,Nat.div_mul_cancel h.dv]
  have hi := (card_le_card (ray_sub hxy h.inner h1.le)).trans (card_insert_le ..)
  rw [ray_size _ _ hh] at hi
  exact hi

end PairRay.RankPrime
end
end Conjectures.Erdos272
