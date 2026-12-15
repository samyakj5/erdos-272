module

public import LeanNext.ADClipWeight

/-! paper/tex/pairs.tex, Lemma lem:pairs-clipped.  The difference between
the debit and credit also restricts the set of available orders.
Order 12 needs both exterior levels 4 and 6, so the allowance for 12
may be raised by two.  Use the slack per represented order to discount
the corresponding exterior count before taking its maximum with the
missing-order term. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipSlack
open Finset WorstPoint CoverGraph PriceLink PairRay ADClip99
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B : Block} {n k g q t m j z : ℕ} {c x y : ℤ}

def give (u : ℕ) : ℕ := rebate u + if u = 12 then 2 else 0
/-- Use the elementary upper bound for charges, so evaluation of the
certificate does not depend on the existential filter in charges. -/
def slack (u : ℕ) : ℕ :=
  u.totient + give u - ((u.minFac-1) + 2*u.primeFactors.card)

/-- The five ordinary rebates are paid as in PairRay.rebate_bound.
An additional payment at 12 uses the new level 4. -/
theorem allowance {D : Finset ℕ} (hd : ∀ u ∈ D, u ∣ g) (hg : g ≠ 0) :
    ∑ u ∈ D, give u ≤ 2 * (levels D g).card := by
  let H := levels D g
  let W (u : ℕ) := if u ∈ H then 1 else 0
  have hs : W 1 + W 2 + W 3 + W 4 + W 5 + W 6 ≤ H.card := by
    let A : Finset ℕ := {1,2,3,4,5,6}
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
  have h124 : 12 ∈ D → 4 ∈ H := fun h =>
    level_present hd hg (p := 3) (by decide) h
  have h126 : 12 ∈ D → 6 ∈ H := fun h =>
    level_present hd hg (p := 2) (by decide) h
  have a : (if 2 ∈ D then 1 else 0) ≤ W 1 := by
    by_cases h : 2 ∈ D <;> simp [W,h,h2]
  have b : (if 3 ∈ D then 1 else 0) ≤ W 1 := by
    by_cases h : 3 ∈ D <;> simp [W,h,h3]
  have d : (if 6 ∈ D then 4 else 0) ≤ 2*W 2+2*W 3 := by
    by_cases h : 6 ∈ D <;> simp [W,h,h62,h63]
  have e : (if 10 ∈ D then 2 else 0) ≤ 2*W 5 := by
    by_cases h : 10 ∈ D <;> simp [W,h,h10]
  have f : (if 12 ∈ D then 2 else 0) ≤ 2*W 6 := by
    by_cases h : 12 ∈ D <;> simp [W,h,h126]
  have f' : (if 12 ∈ D then 2 else 0) ≤ 2*W 4 := by
    by_cases h : 12 ∈ D <;> simp [W,h,h124]
  simp only [give,rebate,sum_add_distrib,sum_ite_eq']
  change _ ≤ 2 * H.card
  omega

theorem controlled (lt : x < y) :
    debit G x y + (∑ u ∈ orders G x y, slack u) ≤ credit G x y := by
  have each (u : ℕ) (hu : u ∈ orders G x y) :
      ((charges u).card + 2*u.primeFactors.card) + slack u ≤ u.totient + give u := by
    have h := charge_le_totient (order_lt hu)
    have hc := charges_le (order_lt hu)
    unfold slack give
    omega
  have score := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib (f := Nat.totient) (g := give)] at score
  have pay := allowance (D := orders G x y) (g := (y-x).natAbs)
    (fun _ hu => order_dvd hu) (by omega)
  unfold debit credit
  omega

def fee (g t q z u : ℕ) : ℕ :=
  max (ADSharp.missing u) (value g t q u - z*slack u)

def PassCost (t q z m : ℕ) :=
  ∀ g ∈ range 99, (∑ u ∈ g.divisors, fee g t q z u) ≤ m

instance (t q z m : ℕ) : Decidable (PassCost t q z m) := by
  unfold PassCost
  infer_instance

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
private theorem whole : PassCost 0 99 3 12 := by decide +kernel
private theorem inner : PassCost 3 9 3 10 := by decide +kernel
private theorem short : PassCost 5 7 1 10 := by decide +kernel
end

theorem combine_cost (D : Finset ℕ) (sub : D ⊆ g.divisors) (t q z : ℕ) :
    (∑ u ∈ g.divisors, if u ∈ D then 0 else ADSharp.missing u) +
      (∑ u ∈ D, value g t q u) ≤
    (∑ u ∈ g.divisors, fee g t q z u) + z*(∑ u ∈ D, slack u) := by
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      (if u ∈ D then 0 else ADSharp.missing u) + (if u ∈ D then value g t q u else 0) ≤
        fee g t q z u + (if u ∈ D then z*slack u else 0) := by
    unfold fee
    split <;> omega
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib (f := fee g t q z),
    ← sum_filter,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,← mul_sum] at h
  exact h

theorem short_bound (data : ClassData G x y k) (lt : x < y) (inside : Inside 99 G)
    (sh : Shared G) (ne : G.Nonempty) (pass : PassCost t q z m)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) :
    G.card ≤ m + z*(∑ u ∈ orders G x y, slack u) := by
  have cap := pass _ (ADClipWeight.gap_mem data lt inside ne)
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have two := Nat.add_le_add (ADClip99.outer data lt inside sh ht hq false)
    (ADClip99.outer data lt inside sh ht hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => ADClip99.capacity lt hx hy t q u)
  have h := combine_cost (g := (y-x).natAbs) (orders G x y) (filter_subset ..) t q z
  have charge := (ADHeight.cover data lt sh).trans
    ((Nat.add_le_add (ADSharp.gaps_cost data.good lt) e).trans h)
  omega

theorem check (k j : ℕ) (pair : k = 11 ∧ j = 5 ∨ k = 13 ∧ j = 6) :
    CoreCheck 99 k (k-j) := by
  intro H a b lt inside data sh three_rows _ volume _ tight
  have ne : H.Nonempty := card_pos.mp (by omega)
  have size : (occupied H).card ≤ k+99 := by
    have sub : occupied H ⊆ board 99 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  have balance := controlled (G := H) lt
  have start := short_bound data lt inside sh ne whole (.inr rfl) size
  by_contra! bad
  have mid := short_bound data lt inside sh ne inner (.inl (by omega)) (by omega)
  have stop := short_bound data lt inside sh ne short (.inl (by omega)) (by omega)
  omega

theorem five (w : Witness F n c B) (hn : 11 ≤ B.card) (hu : n ≤ 99) :
    Price ((board n).erase c) (avoidRows F c) (n-5) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check 11 5 (.inl ⟨rfl,rfl⟩))
  rwa [show n-11+(11-5) = n-5 by omega] at p

theorem six (w : Witness F n c B) (hn : 13 ≤ B.card) (hu : n ≤ 99) :
    Price ((board n).erase c) (avoidRows F c) (n-6) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check 13 6 (.inr ⟨rfl,rfl⟩))
  rwa [show n-13+(13-6) = n-6 by omega] at p

end
end Conjectures.Erdos272.Middle.ADClipSlack

