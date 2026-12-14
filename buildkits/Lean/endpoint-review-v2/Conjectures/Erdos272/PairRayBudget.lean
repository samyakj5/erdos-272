module

public import Conjectures.Erdos272.PairRaySides

/-! Interior-point requirements for the represented orders. The only deficits arise at five small orders. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z t : ℤ} {d e g r p q u v : ℕ} {S T U P Q : Block} {F G : Family}

/-- Small order allowances, paid from the exterior groups in the next lemma. -/
def rebate (u : ℕ) : ℕ :=
  (if u = 2 then 1 else 0) + (if u = 3 then 1 else 0) +
  (if u = 6 then 4 else 0) + (if u = 10 then 2 else 0) + (if u = 12 then 2 else 0)

theorem charges_le (hu : 1 < u) : (charges u).card ≤ u.minFac - 1 := by
  have hp := (Nat.minFac_prime hu.ne').two_le
  have h := card_le_card (show charges u ⊆ Icc 2 u.minFac from filter_subset ..)
  rw [Nat.card_Icc] at h
  omega

theorem one_prime (hu : 1 < u) (hs : u.primeFactors = {u.minFac}) {m : ℕ}
    (hm : 0 < m) (he : u = m * u.minFac) :
    (charges u).card + 2 ≤ m * (u.minFac-1) + rebate u := by
  have hp := Nat.minFac_prime hu.ne'
  have hp2 := hp.two_le
  have hh : charges u ⊆ (Ico 2 u.minFac).erase 4 := by
    intro i hi
    obtain ⟨hi',hip,q,hq,hq'⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi'
    rw [hs,mem_singleton] at hq
    have h4 := hip.eq_two_or_odd
    exact mem_erase.mpr ⟨by omega,mem_Ico.mpr ⟨h1,by omega⟩⟩
  have hcard := card_le_card (hh.trans (erase_subset ..))
  rw [Nat.card_Ico] at hcard
  by_cases hm1 : m = 1
  · rw [hm1,one_mul] at he ⊢
    by_cases hp5 : 5 ≤ u.minFac
    · have hc := card_le_card hh
      rw [card_erase_of_mem (mem_Ico.mpr (show 2 ≤ 4 ∧ 4 < u.minFac by omega)),
          Nat.card_Ico] at hc
      omega
    have h23 : u = 2 ∨ u = 3 := by have := hp.eq_two_or_odd; omega
    rcases h23 with h|h
    · have hr : rebate u = 1 := by rw [h]; decide
      omega
    · have hr : rebate u = 1 := by rw [h]; decide
      omega
  have hm2 : 2 ≤ m := by omega
  have := Nat.mul_le_mul_right (u.minFac-1) hm2
  omega

theorem two_primes (hu : 1 < u) {m : ℕ} (hm : 0 < m)
    (hq : q.Prime) (hpq : u.minFac < q) (he : u = m * (u.minFac * q)) :
    (charges u).card + 4 ≤ m * ((u.minFac-1)*(q-1)) + rebate u := by
  have hp := (Nat.minFac_prime hu.ne').two_le
  have hl := charges_le hu
  have h1 := Nat.le_mul_of_pos_left ((u.minFac-1)*(q-1)) hm
  by_cases hp3 : 3 ≤ u.minFac
  · have hh : u.minFac + 3 ≤ (u.minFac-1)*(q-1) := by
      have hq' : u.minFac ≤ q - 1 := by omega
      have hmul := Nat.mul_le_mul_left (u.minFac-1) hq'
      have hp' : u.minFac - 1 + 1 = u.minFac := by omega
      nlinarith
    omega
  have hp2 : u.minFac = 2 := by omega
  rw [hp2] at he h1 ⊢
  simp only [show (2:ℕ)-1=1 by decide,one_mul] at h1 ⊢
  by_cases hq6 : 6 ≤ q
  · omega
  have h35 : q = 3 ∨ q = 5 := by have := hq.eq_two_or_odd; omega
  rcases h35 with h|h
  · rw [h] at he ⊢
    by_cases h3 : 3 ≤ m
    · omega
    have hr : u = 6 ∨ u = 12 := by omega
    rcases hr with hr|hr
    · have hr' : rebate u = 4 := by rw [hr]; decide
      omega
    · have hr' : rebate u = 2 := by rw [hr]; decide
      omega
  · rw [h] at he ⊢
    by_cases h2 : 2 ≤ m
    · omega
    have hr : u = 10 := by omega
    have hr' : rebate u = 2 := by rw [hr]; decide
    omega

theorem odd_product (T : Finset ℕ) (hs : 2 ≤ T.card)
    (hp : ∀ i ∈ T, i.Prime ∧ 3 ≤ i) :
    2*T.card + 3 ≤ ∏ i ∈ T, (i-1) := by
  obtain ⟨r,hr,hr5⟩ : ∃ r ∈ T, 5 ≤ r := by
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp hs
    have ha' := hp a ha
    have hb' := hp b hb
    have h1 := ha'.1.eq_two_or_odd
    have h2 := hb'.1.eq_two_or_odd
    by_cases h : 5 ≤ a
    · exact ⟨a,ha,h⟩
    · exact ⟨b,hb,by omega⟩
  have hk : (∏ _ ∈ T.erase r, (2 : ℕ)) ≤ ∏ i ∈ T.erase r, (i-1) := by
    apply prod_le_prod
    intro i hi
    have := (hp i (mem_erase.mp hi).2).2
    omega
  rw [prod_const,card_erase_of_mem hr] at hk
  rw [← mul_prod_erase T _ hr]
  have := Nat.lt_two_pow_self (n := T.card-1)
  exact le_trans (show 2*T.card+3 ≤ 4 * 2^(T.card-1) by omega)
    (Nat.mul_le_mul (by omega) hk)

theorem cost_bound (hu : 1 < u) {m : ℕ} (hm : 0 < m)
    (he : u = m * ∏ p ∈ u.primeFactors, p) :
    (charges u).card + 2*u.primeFactors.card ≤
      m * (∏ p ∈ u.primeFactors, (p-1)) + rebate u := by
  have hp := Nat.minFac_prime hu.ne'
  have hp2 := hp.two_le
  have hpm : u.minFac ∈ u.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd u,by omega⟩
  let T := u.primeFactors.erase u.minFac
  have hT : u.primeFactors = insert u.minFac T := (insert_erase hpm).symm
  have hmiss : u.minFac ∉ T := notMem_erase _ _
  have hmin : ∀ p ∈ T, p.Prime ∧ u.minFac < p := by
    intro p h
    obtain ⟨hn,hp⟩ := mem_erase.mp h
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨h1,lt_of_le_of_ne (Nat.minFac_le_of_dvd h1.two_le h2) hn.symm⟩
  by_cases h0 : T = ∅
  · rw [h0] at hT
    have hsingle : u.primeFactors = {u.minFac} := by simpa using hT
    rw [hsingle,prod_singleton] at he
    rw [hsingle,card_singleton,prod_singleton,mul_one]
    exact one_prime hu hsingle hm he
  by_cases h1 : T.card = 1
  · obtain ⟨q,hq⟩ := card_eq_one.mp h1
    obtain ⟨hqp,hq'⟩ := hmin q (hq.symm ▸ mem_singleton_self _)
    rw [hT, prod_insert hmiss,hq,prod_singleton] at he
    rw [hT,card_insert_of_notMem hmiss,prod_insert hmiss,hq,card_singleton,prod_singleton]
    exact two_primes hu hm hqp hq' he
  have hs : 2 ≤ T.card := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0); omega
  have hl := odd_product T hs (fun i hi =>
    ⟨(hmin i hi).1, by have := (hmin i hi).2; omega⟩)
  have ha := charges_le hu
  rw [hT, card_insert_of_notMem hmiss,prod_insert hmiss]
  have hh := Nat.mul_le_mul_left (u.minFac-1) hl
  have hpos : 1 ≤ u.minFac-1 := by omega
  have hbig := Nat.le_mul_of_pos_left ((u.minFac-1) * (∏ p ∈ T, (p-1))) hm
  have h0 : (charges u).card + 2 * (T.card + 1) ≤ (u.minFac-1) * (2*T.card+3) := by
    nlinarith
  exact le_trans (h0.trans (hh.trans hbig)) (Nat.le_add_right ..)

theorem level_present {D : Finset ℕ} {h : ℕ} (hd : ∀ u ∈ D, u ∣ g) (hg : g ≠ 0)
    (hp : p.Prime) (hu : h*p ∈ D) : h ∈ levels D g := by
  have hprod := hd _ hu
  have hdiv := dvd_trans (dvd_mul_right h p) hprod
  have hpos : 0 < g/h := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdiv) (by omega)
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,hg⟩,p,
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,Nat.dvd_div_of_mul_dvd hprod,hpos.ne'⟩,hu⟩⟩

theorem rebate_bound {D : Finset ℕ} (hd : ∀ u ∈ D, u ∣ g) (hg : g ≠ 0) :
    ∑ u ∈ D, rebate u ≤ 2 * (levels D g).card := by
  let H := levels D g
  let W (u : ℕ) := if u ∈ H then 1 else 0
  have hs : W 1 + W 2 + W 3 + W 5 + W 6 ≤ H.card := by
    let A : Finset ℕ := {1,2,3,5,6}
    have hh : (∑ i ∈ A, W i) ≤ H.card := by
      unfold W
      rw [sum_boole,Nat.cast_id]
      exact card_le_card fun _ hi => (mem_filter.mp hi).2
    simp [A] at hh
    omega
  have h2 : 2 ∈ D → 1 ∈ H := fun h =>
    level_present hd hg (p := 2) (by decide) h
  have h3 : 3 ∈ D → 1 ∈ H := fun h =>
    level_present hd hg (p := 3) (by decide) h
  have h62 : 6 ∈ D → 2 ∈ H := fun h =>
    level_present hd hg (p := 3) (by decide) h
  have h63 : 6 ∈ D → 3 ∈ H := fun h =>
    level_present hd hg (p := 2) (by decide) h
  have h10 : 10 ∈ D → 5 ∈ H := fun h =>
    level_present hd hg (p := 2) (by decide) h
  have h12 : 12 ∈ D → 6 ∈ H := fun h =>
    level_present hd hg (p := 2) (by decide) h
  have a : (if 2 ∈ D then 1 else 0) ≤ W 1 := by
    by_cases h : 2 ∈ D <;> simp [W,h,h2]
  have b : (if 3 ∈ D then 1 else 0) ≤ W 1 := by
    by_cases h : 3 ∈ D <;> simp [W,h,h3]
  have c : (if 6 ∈ D then 4 else 0) ≤ 2*W 2+2*W 3 := by
    by_cases h : 6 ∈ D <;> simp [W,h,h62,h63]
  have d : (if 10 ∈ D then 2 else 0) ≤ 2*W 5 := by
    by_cases h : 10 ∈ D <;> simp [W,h,h10]
  have e : (if 12 ∈ D then 2 else 0) ≤ 2*W 6 := by
    by_cases h : 12 ∈ D <;> simp [W,h,h12]
  simp only [rebate,sum_add_distrib,sum_ite_eq']
  change _ ≤ 2 * H.card
  omega

end PairRay

end
end Conjectures.Erdos272
