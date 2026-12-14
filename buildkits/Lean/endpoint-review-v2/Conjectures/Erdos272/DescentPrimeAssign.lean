module

public import Conjectures.Erdos272.DescentRankPrime

/-! Two exterior slots may be used only at the shorter progression orders. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.RankPrime
open scoped Classical
open PairRay.Descent (claims claims_bound amount amount_comm)
open PairRay.Rank (orders rank rank_bound rank_comm)
variable {n k r : ℕ} {S : Block} {F : Family} {x y : ℤ}

def tracked (k : ℕ) (x y : ℤ) (r : ℕ) :=
  r.primeFactors.filter fun p => (y-x).natAbs/r + p ≤ k

def premium (n k : ℕ) (x y : ℤ) (r p : ℕ) :=
  if (y-x).natAbs/r*p < k then amount n r x y else min 1 (amount n r x y)

def group (F : Family) (k : ℕ) (x y : ℤ) (r p : ℕ) :=
  (claims F x y r p).filter fun S => rank S x y < k

theorem group_size {p : ℕ} (hf : Good F) (hb : Inside n F) (hxy : x < y)
    (hr : r ∣ (y-x).natAbs) (hp : p ∈ r.primeFactors) :
    (group F k x y r p).card ≤ premium n k x y r p := by
  have hc := (card_filter_le (claims F x y r p) (fun S => rank S x y < k)).trans
    (claims_bound hf hb hxy hr hp)
  unfold premium
  split
  · exact hc
  next h =>
    refine le_min ?_ hc
    apply le_trans _ ((holes_bound hf hxy (r/p)).trans (by split <;> omega))
    apply card_le_card
    intro S hs
    obtain ⟨hs,hh⟩ := mem_filter.mp hs
    rcases mem_union.mp hs with hs|hs
    · exact hs
    rcases mem_union.mp hs with hi|hi
    · exact (h ((order_outer hxy (mem_filter.mp hi).2).trans_lt hh)).elim
    exact (h ((order_outer hxy (mem_filter.mp hi).2).trans_lt hh)).elim

theorem assigned (hxy : x < y) (hs : S ∈ F) (hx : x ∈ S) (hy : y ∈ S)
    (h : ¬ AP (reach S x y)) (he : rank S x y < k) :
    ∃ r ∈ Rank.orders k x y, ∃ p ∈ tracked k x y r, S ∈ group F k x y r p := by
  have hg : (y-x).natAbs ≠ 0 := by omega
  rcases certificates hxy hx hy h with ⟨r,hr⟩ | ⟨r,p,b,hp⟩
  · have hpp : ∃ p ∈ ((y-x).natAbs/r).primeFactors, ∃ q ∈ ((y-x).natAbs/r).primeFactors, q < p := by
      obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hr.many
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨q,hq,p,hp,h⟩
      exact ⟨p,hp,q,hq,h⟩
    obtain ⟨p,hp,q,hq,hpq⟩ := hpp
    have hd := (hr.present p hp).dvd
    have hlt := Nat.mul_lt_mul_of_pos_left hpq (Nat.pos_of_dvd_of_pos hr.dv (by omega))
    have hb := (rank_bound hxy (hr.present p hp) (hr.present q hq) hlt).trans_lt he
    have he' := (order_prime hxy (Nat.pos_of_dvd_of_pos hr.dv (by omega))
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq.ne'
      (hr.present p hp) (hr.present q hq)).trans_lt he
    refine ⟨r*p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hg⟩,hb⟩,p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,dvd_mul_left ..,
        (Nat.pos_of_dvd_of_pos hd (by omega)).ne'⟩,by omega⟩,
      mem_filter.mpr ⟨mem_union_left _ ?_,he⟩⟩
    rw [Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hp).pos]
    exact mem_filter.mpr ⟨hs,hr⟩
  have hr := Nat.pos_of_dvd_of_pos hp.dv (show 0 < (y-x).natAbs by omega)
  have hd := Nat.div_lt_self hr (Nat.prime_of_mem_primeFactors hp.prime).one_lt
  have hray := subray hp.inner (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp.prime)) hp.dv hr
  have hb := (rank_bound hxy hray hp.inner hd).trans_lt he
  have he' := (order_outer hxy hp).trans_lt he
  have hp1 := (Nat.prime_of_mem_primeFactors hp.prime).pos
  have hj := Nat.div_pos (Nat.le_of_dvd (show 0 < (y-x).natAbs by omega) hp.dv) hr
  have ht : (y-x).natAbs/r + p ≤ k := by
    let j := (y-x).natAbs/r
    have h1 := Nat.mul_le_mul_left (j-1) hp1
    have h2 := congrArg (fun a => a*p) (Nat.sub_add_cancel (show 1 ≤ j from hj))
    change j*p < k at he'
    change j+p ≤ k
    linarith only [h1,h2,he',Nat.sub_add_cancel (show 1 ≤ j from hj)]
  refine ⟨r,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hp.dv,hg⟩,hb⟩,p,mem_filter.mpr ⟨hp.prime,ht⟩,
    mem_filter.mpr ⟨mem_union_right _ ?_,he⟩⟩
  cases b
  · exact mem_union_left _ (mem_filter.mpr ⟨hs,hp⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hs,hp⟩)

def lineCost (n k : ℕ) (x y : ℤ) :=
  ∑ r ∈ Rank.orders k x y, ∑ p ∈ tracked k x y r, premium n k x y r p

theorem exceptional_lt (hf : Good F) (hb : Inside n F) (hx : Star F x) (hy : Star F y)
    (hxy : x < y) :
    (F.filter fun S => ¬ AP (reach S x y) ∧ rank S x y < k).card ≤ lineCost n k x y := by
  let U := (Rank.orders k x y).sigma (tracked k x y)
  have h₁ : (F.filter fun S => ¬ AP (reach S x y) ∧ rank S x y < k).card ≤
      ∑ i ∈ U, (group F k x y i.1 i.2).card := by
    apply count_cover
    intro S hs
    obtain ⟨hs,h,he⟩ := mem_filter.mp hs
    obtain ⟨r,hr,p,hp,ha⟩ := assigned hxy hs (hx hs) (hy hs) h he
    exact ⟨⟨r,p⟩,mem_sigma.mpr ⟨hr,hp⟩,ha⟩
  apply h₁.trans
  unfold U
  rw [lineCost,sum_sigma]
  apply sum_le_sum
  intro r hr
  have hd := Nat.dvd_of_mem_divisors (mem_filter.mp hr).1
  exact sum_le_sum (fun _ hp => group_size hf hb hxy hd (mem_filter.mp hp).1)

theorem exceptional (hf : Good F) (hb : Inside n F) (hx : Star F x) (hy : Star F y)
    (hxy : x ≠ y) :
    (F.filter fun S => ¬ AP (neighbours S x y) ∧ rank S x y < k).card ≤ lineCost n k x y := by
  change (F.filter fun S => ¬ AP (reach S x y) ∧ rank S x y < k).card ≤ _
  rcases lt_or_gt_of_ne hxy with h|h
  · exact exceptional_lt hf hb hx hy h
  simp_rw [reach_comm _ x y,rank_comm _ x y]
  have he : lineCost n k x y = lineCost n k y x := by
    simp_rw [lineCost,Rank.orders,tracked,premium,amount_comm n _ x y,show (y-x).natAbs=(x-y).natAbs by omega]
  rw [he]
  exact exceptional_lt hf hb hy hx h

end PairRay.RankPrime
end
end Conjectures.Erdos272
