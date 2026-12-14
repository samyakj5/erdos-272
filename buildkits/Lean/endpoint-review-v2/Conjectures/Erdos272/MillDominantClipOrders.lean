module

public import Conjectures.Erdos272.ReduceClippedFactors

/-! Missing and represented orders are disjoint. Each exterior fee depends on its prime. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

namespace SharpClip

variable {L K j i k w A C m V W : ℕ}

def limit (t p L d : ℕ) := min (2*t) (L/(d*p))

theorem ticket_both (hf : Good G) (hxy : x < y) (hx : x ∈ board n) (hy : y ∈ board n)
    (t u : ℕ) (_hp : p ∈ u.primeFactors) :
    (∑ b : Bool, ∑ S ∈ G, ticket S x y n t u p b) ≤
      limit t p (n-(y-x).natAbs) ((y-x).natAbs/u) := by
  have h1 := ticket_one hf hxy n t u p true
  have h2 := ticket_one hf hxy n t u p false
  rw [Fintype.sum_bool]
  unfold limit
  apply le_min
  · omega
  let r := (y-x).natAbs/u
  have he : spanRoom n x y true + spanRoom n x y false ≤ n-(y-x).natAbs := by
    have := mem_board.mp hx
    have := mem_board.mp hy
    simp only [spanRoom,Bool.false_eq_true,↓reduceIte]
    omega
  have hd : spanRoom n x y true/(r*p) + spanRoom n x y false/(r*p) ≤
      (spanRoom n x y true + spanRoom n x y false)/(r*p) := Nat.div_add_div_le_add_div
  apply le_trans _ (hd.trans (Nat.div_le_div_right he))
  exact Nat.add_le_add (h1.trans (min_le_right ..)) (h2.trans (min_le_right ..))

theorem pure_total (hf : Good G) (hxy : x < y) (hx : x ∈ board n) (hy : y ∈ board n)
    (t : ℕ) :
    ∑ S ∈ G, outerCost G S x y n t ≤
      ∑ u ∈ orders G x y, ∑ p ∈ u.primeFactors,
        limit t p (n-(y-x).natAbs) ((y-x).natAbs/u) := by
  unfold outerCost
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  rw [sum_comm]
  have hm (p : ℕ) (hp : p ∈ u.primeFactors) :
      (∑ S ∈ G, ∑ b : Bool, ticket S x y n t u p b) ≤
        limit t p (n-(y-x).natAbs) ((y-x).natAbs/u) := by
    rw [sum_comm]
    exact ticket_both hf hxy hx hy t u hp
  exact sum_le_sum hm

theorem no_join (hf : Good F) (hs : S ∈ F) (ht : T ∈ F) (hxy : x < y)
    (a : Hole S x y r) (b : joins T x y r) : False := by
  have ne : S ≠ T := fun h => a.missing (h.symm ▸ b)
  have allP (p : ℕ) (hp : p ∈ ((y-x).natAbs/r).primeFactors) : joins T x y (r*p) := by
    have h := Nat.mul_dvd_of_dvd_div a.dv (Nat.dvd_of_mem_primeFactors hp)
    exact subray b (dvd_mul_right ..) h (Nat.pos_of_dvd_of_pos h (by omega))
  obtain ⟨e,he⟩ := hf hs ht ne
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp a.many
  have hd := common_dvd hxy (a.present p hp) (allP p hp) he
  have hd' := common_dvd hxy (a.present q hq) (allP q hq) he
  have hc := Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq) |>.mpr hpq
  have hr : e ∣ r := by
    have := Nat.dvd_gcd hd hd'
    simpa [Nat.gcd_mul_left,hc.gcd_eq_one] using this
  obtain ⟨_,hs',_,hx,hy⟩ := a.present p hp
  obtain ⟨_,ht',_,hx',hy'⟩ := allP p hp
  have hij : joins S x y e := ⟨_, inter_subset_left, he,
    mem_inter.mpr ⟨hs' hx,ht' hx'⟩, mem_inter.mpr ⟨hs' hy,ht' hy'⟩⟩
  exact a.missing (subray hij hr a.dv (Nat.pos_of_dvd_of_pos a.dv (by omega)))

theorem nonpure_total (hf : Good G) (hxy : x < y) (t : ℕ) :
    (∑ S ∈ G, if ∃ r, Hole S x y r then t else 0) ≤
      ∑ u ∈ (y-x).natAbs.divisors \ orders G x y, missingFee t u.primeFactors.card := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  have hl : (G.filter (fun S => ∃ r, Hole S x y r)).card ≤
      ∑ u ∈ g.divisors \ orders G x y, (holes G x y (g/u)).card := by
    apply count_cover
    intro S hs
    obtain ⟨hs,r,hr⟩ := mem_filter.mp hs
    refine ⟨g/r,mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hr.dv,hg⟩,?_⟩,
      mem_filter.mpr ⟨hs,?_⟩⟩
    · intro hc
      obtain ⟨_,_,T,ht,hT⟩ := mem_filter.mp hc
      change joins T x y (g/(g/r)) at hT
      rw [Nat.div_div_self hr.dv hg] at hT
      exact no_join hf hs ht hxy hr hT
    rwa [Nat.div_div_self hr.dv hg]
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply (Nat.mul_le_mul_right t hl).trans
  rw [sum_mul]
  apply sum_le_sum
  intro u hu
  have h := holes_bound hf hxy (g/u)
  rw [show (y-x).natAbs = g from rfl,Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_sdiff.mp hu).1) hg] at h
  exact (Nat.mul_le_mul_right t h).trans_eq (by unfold missingFee; split <;> simp)


def primeCost (t L d u : ℕ) := ∑ p ∈ u.primeFactors, limit t p L d

def charge (t L g u : ℕ) :=
  max (missingFee t u.primeFactors.card) (primeCost t L (g/u) u - u.totient)

def clippedFee (t L g : ℕ) := ∑ u ∈ g.divisors, charge t L g u

theorem clipped_fee_lt (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y)
    (hxy : x < y) (hx' : x ∈ board n) (hy' : y ∈ board n) (t : ℕ) :
    ∑ S ∈ G, clipped t S ≤ n + clippedFee t (n-(y-x).natAbs) (y-x).natAbs := by
  let g := (y-x).natAbs
  let P := fun u : ℕ => primeCost t (n-g) (g/u) u
  have hu (u : ℕ) (_ : u ∈ orders G x y) : P u ≤ (P u-u.totient)+u.totient := by omega
  have hs := sum_le_sum hu
  rw [sum_add_distrib] at hs
  have hv : orders G x y ⊆ g.divisors := filter_subset ..
  have hd := sum_le_sum (s:=orders G x y) (fun u _ =>
    show P u-u.totient ≤ charge t (n-g) g u from le_max_right ..)
  have he := sum_le_sum (s:=g.divisors \ orders G x y) (fun u _ =>
    show missingFee t u.primeFactors.card ≤ charge t (n-g) g u from le_max_left ..)
  have hj := sum_sdiff hv (f:=charge t (n-g) g)
  have hw := sum_le_sum (s:=G) (fun S hS => clipped_row (t:=t) hxy hS (hb hS) (hx hS) (hy hS))
  rw [sum_add_distrib,sum_add_distrib] at hw
  have hq := pure_total hf hxy hx' hy' t
  have hr := nonpure_total hf hxy t
  have hp := private_sum hf hb hx hy
  have hi := occupied_orders G hxy
  unfold clippedFee
  unfold P primeCost g at hs hd
  unfold g at he hj
  omega

theorem clipped_fee (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y)
    (hne : x ≠ y) (hx' : x ∈ board n) (hy' : y ∈ board n) (t : ℕ) :
    ∑ S ∈ G, clipped t S ≤ n + clippedFee t (n-(y-x).natAbs) (y-x).natAbs := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact clipped_fee_lt hf hb hx hy h hx' hy' t
  rw [show (y-x).natAbs = (x-y).natAbs by omega]
  exact clipped_fee_lt hf hb hy hx h hy' hx' t



end SharpClip

end PairRay


end
end Conjectures.Erdos272
