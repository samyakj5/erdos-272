module

public import LeanNext.ADClipEleven

/-! At three units of available discrepancy, if six is absent then
only primes and the order four can be represented. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipSparse
open Finset WorstPoint CoverGraph PriceLink PairRay ADClip87
open ADClipPrime (descend)
open ADClipMix (bill loss distant gap_cost)
open ADClipSlack (slack give)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B S : Block} {n k g q t m j r p : ℕ} {c x y : ℤ} {b : Bool}

theorem per :
    debit G x y + (∑ u ∈ orders G x y, loss u) ≤
      (∑ u ∈ orders G x y, u.totient) + ∑ u ∈ orders G x y, give u := by
  have each (u : ℕ) (hu : u ∈ orders G x y) :
      ((charges u).card + 2*u.primeFactors.card) + loss u ≤ u.totient + ADClipSlack.give u := by
    by_cases eight : u = 8
    · subst u
      have hn : (charges 8).card = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨range',_,q,hq,ne⟩ := mem_filter.mp hp
        obtain ⟨lo,hi⟩ := mem_Icc.mp range'
        have f : (8 : ℕ).minFac = 2 := by decide +kernel
        have prime : (8 : ℕ).primeFactors = {2} := by decide +kernel
        rw [prime,mem_singleton] at hq
        omega
      rw [hn]
      decide +kernel
    have h := charge_le_totient (order_lt hu)
    have hc := charges_le (order_lt hu)
    unfold loss slack ADClipSlack.give
    rw [ite_eq_right eight]
    omega
  have score := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib (f := Nat.totient) (g := ADClipSlack.give)] at score
  exact score

theorem budget (data : ClassData G x y k) (lt : x < y) (sh : Shared G) (ne : G.Nonempty) :
    G.card + 2 + (distant G x y).card + (∑ u ∈ orders G x y, bill u) +
      2*(levels (orders G x y) (y-x).natAbs).card ≤
      (occupied G).card + ∑ u ∈ orders G x y, give u := by
  have dis := gap_cost data.good lt
  let W := ((occupied G).erase x).erase y
  have hw : OffBoard G W x y :=
    fun T ht z hz zx zy => mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,row_sub ht hz⟩⟩
  have hi : ∑ a ∈ orders G x y, a.totient ≤ (interior (ADClipSix.close W x y) x y).card := by
    refine (interior_count lt hw).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hz',hl,hr⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hz',by omega⟩,hl,hr⟩
  have hl := ADClipSix.side_bound_near data.good lt hw false
  have hr := ADClipSix.side_bound_near data.good lt hw true
  have ht := count_regions (ADClipSix.close W x y) lt
  have hc := ADHeight.cover data lt sh
  obtain ⟨S,hs⟩ := ne
  have hx := row_sub hs (data.left hs)
  have hy : y ∈ (occupied G).erase x := mem_erase.mpr ⟨lt.ne.symm,row_sub hs (data.right hs)⟩
  have hn := card_pos.mpr (show ((occupied G).erase x).Nonempty from ⟨y,hy⟩)
  have hwc : W.card + 2 = (occupied G).card := by
    unfold W
    rw [card_erase_of_mem hy,card_erase_of_mem hx]
    rw [card_erase_of_mem hx] at hn
    omega
  have creditCap := per (G := G) (x := x) (y := y)
  unfold debit at creditCap
  rw [sum_add_distrib,← mul_sum] at creditCap
  have sub : ADClipSix.close W x y ⊆ W := filter_subset ..
  have dist : distant G x y ⊆ W \ ADClipSix.close W x y := by
    intro z hz
    obtain ⟨hz',out⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hz'⟩⟩,?_⟩
    intro he
    have := (mem_filter.mp he).2
    omega
  have charge := card_le_card dist
  rw [card_sdiff_of_subset sub] at charge
  have := card_le_card sub
  unfold bill
  rw [sum_add_distrib]
  omega


theorem small (data : ClassData G x y k) (lt : x < y) (sh : Shared G) (ne : G.Nonempty)
    (bad : (occupied G).card ≤ G.card + 5) (six : 6 ∉ orders G x y) :
    (∑ u ∈ orders G x y, bill u) ≤ 1 := by
  let g := (y-x).natAbs
  let D := orders G x y
  have h6 : 6 ∉ D := six
  have h12 : 12 ∉ D := fun h => six (descend lt h (by decide) (by decide))
  have cost := budget data lt sh ne
  have bound : (∑ u ∈ D, bill u) + 2*(levels D g).card ≤ 3 + ∑ u ∈ D, give u := by
    unfold D g
    omega
  have hd (v : ℕ) (hv : v ∈ D) : v ∣ g := order_dvd hv
  have hg : g ≠ 0 := by unfold g; omega
  by_cases big : 2 ≤ (levels D g).card
  · change (∑ u ∈ D, bill u) ≤ 1
    by_cases ten : 10 ∈ D
    · have ht := descend lt ten (v := 2) (by decide) (by decide)
      have h1 : 1 ∈ levels D g := level_present hd hg (p := 2) (by decide) ht
      have h2 : 2 ∈ levels D g := level_present hd hg (p := 5) (by decide) ten
      have h5 : 5 ∈ levels D g := level_present hd hg (p := 2) (by decide) ten
      have sub : ({1,2,5} : Finset ℕ) ⊆ levels D g :=
        insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h5))
      have num := card_le_card sub
      rw [show ({1,2,5} : Finset ℕ).card = 3 by decide] at num
      have pay : (∑ u ∈ D, give u) ≤ 4 := by
        simp only [give,rebate,sum_add_distrib,sum_ite_eq']
        simp [h6,ten,h12]
        split_ifs <;> omega
      omega
    have pay : (∑ u ∈ D, give u) ≤ 2 := by
      simp only [give,rebate,sum_add_distrib,sum_ite_eq']
      simp [h6,ten,h12]
      split_ifs <;> omega
    omega
  refine le_trans (b := 0) ?_ (by decide)
  apply Nat.le_zero.mpr
  apply sum_eq_zero
  intro u hu
  have prime : u.Prime := by
    obtain ⟨a,pa,dvd⟩ := Nat.exists_prime_and_dvd (order_lt hu).ne'
    have mem : a ∈ D := descend lt hu dvd pa.one_lt
    have h1 : 1 ∈ levels D g := level_present hd hg pa (by simpa only [one_mul] using mem)
    have mul : u/a*a = u := Nat.div_mul_cancel dvd
    have hm : u/a*a ∈ D := by rw [mul]; exact hu
    have hv := level_present hd hg pa hm
    have eq := card_le_one.mp (show (levels D g).card ≤ 1 by omega) _ hv _ h1
    rw [eq,one_mul] at mul
    exact mul ▸ pa
  have ne6 : u ≠ 6 := by intro h; subst u; exact (by decide : ¬Nat.Prime 6) prime
  have ne8 : u ≠ 8 := by intro h; subst u; exact (by decide : ¬Nat.Prime 8) prime
  have ne10 : u ≠ 10 := by intro h; subst u; exact (by decide : ¬Nat.Prime 10) prime
  have ne12 : u ≠ 12 := by intro h; subst u; exact (by decide : ¬Nat.Prime 12) prime
  unfold bill loss slack give rebate ADSharp.missing
  rw [Nat.totient_prime prime,prime.minFac_eq,prime.primeFactors,card_singleton]
  split_ifs <;> omega


def rate (g u : ℕ) := max (ADClipTen.missed u)
  (if bill u ≤ 1 then value g 0 87 u else 0)

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
private theorem check : ∀ g ∈ range 87, (∑ u ∈ g.divisors, rate g u) ≤ 8 := by decide +kernel
end

theorem bound (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (ne : G.Nonempty) (inside : Inside 87 G) (bad : (occupied G).card ≤ G.card + 5)
    (six : 6 ∉ orders G x y) : G.card ≤ 8 := by
  have low := small data lt sh ne bad six
  have balance : (∑ u ∈ orders G x y, slack u) ≤ 1 := by
    refine le_trans (sum_le_sum (fun u _ => ?_)) low
    unfold bill loss
    omega
  let D := orders G x y
  let g := (y-x).natAbs
  have sub : D ⊆ g.divisors := filter_subset ..
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      (if u ∈ D then 0 else ADClipTen.missed u) +
      (if u ∈ D then value g 0 87 u else 0) ≤ rate g u := by
    unfold rate
    by_cases h : u ∈ D
    · have hu : bill u ≤ 1 :=
        (single_le_sum (f := bill) (fun _ _ => Nat.zero_le _) h).trans low
      rw [ite_eq_left h,ite_eq_left h,ite_eq_left hu]
      omega
    rw [ite_eq_right h,ite_eq_right h]
    omega
  have h := sum_le_sum one
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at h
  have cap := h.trans (check _ (ADClipLow.gap_mem data lt inside ne))
  have size : (occupied G).card ≤ k+87 := by
    have sub' : occupied G ⊆ board 87 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub'
    rw [card_board] at this
    omega
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have two := Nat.add_le_add (outer data lt inside sh (t := 0) (.inr rfl) size false)
    (outer data lt inside sh (t := 0) (.inr rfl) size true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => capacity lt hx hy 0 87 u)
  exact (ADHeight.cover data lt sh).trans
    ((Nat.add_le_add (ADClipTen.gap_cost data.good lt balance) e).trans cap)

end
end Conjectures.Erdos272.Middle.ADClipSparse

