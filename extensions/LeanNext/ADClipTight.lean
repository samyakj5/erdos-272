module

public import LeanNext.ADClipMarks

/-! Heights nine and ten. Work with the effective discrepancy and separate
the only two small gaps that can still pay for ten rows. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipTight
open Finset WorstPoint CoverGraph PriceLink PairRay ADClip87 ADClipEleven
open ADClipMix (bill paid high_order)
open ADClipMarks (special)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B S : Block} {n k g q t m j r p cut z d : ℕ} {c x y : ℤ} {b : Bool}

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
private theorem start : PassFee 1 0 0 87 0 11 := by decide +kernel
private theorem finish : PassFee 1 4 4 5 0 7 := by decide +kernel
private theorem other : ∀ g ∈ range 87, 6 ∣ g → g ∉ special →
    (∑ u ∈ g.divisors, fee 1 0 g 2 6 0 u) ≤ 9 := by decide +kernel
end

theorem local_bound (d cut : ℕ) (data : ClassData G x y k) (lt : x < y)
    (six : 6 ∈ orders G x y) (budget : (∑ u ∈ orders G x y, bill u) ≤ d+2) (inside : Inside 87 G) (sh : Shared G) (ne : G.Nonempty)
    (ban : ∀ S ∈ G, ∀ r p b, Outer S x y r p b → cut ≤ (y-x).natAbs/r*p)
    (cap : (∑ u ∈ (y-x).natAbs.divisors, fee d cut (y-x).natAbs t q z u) ≤ m)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t=0)
    (hq : (occupied G).card ≤ k+q) :
    G.card ≤ m + z*(∑ u ∈ orders G x y, bill u) := by
  have incl := support six budget
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have two := Nat.add_le_add (ADClipTen.selected cut data lt inside sh ban ht hq false)
    (ADClipTen.selected cut data lt inside sh ban ht hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => ADClip87.capacity lt hx hy t q u)
  have h := combine_cost (g := (y-x).natAbs) d cut (orders G x y) (filter_subset ..) incl t q z
  have charge := (ADHeight.cover data lt sh).trans
    ((Nat.add_le_add (gap_cost data.good lt six incl) e).trans h)
  omega

theorem check (k : ℕ) (low : 9 ≤ k) (up : k ≤ 10) : CoreCheck 87 k 3 := by
  intro H a b lt inside data sh three_rows _ _ _ _
  have ne : H.Nonempty := card_pos.mp (by omega)
  have volume := ADVolume.volume data sh ne
  by_contra! bad
  by_cases six : 6 ∈ orders H a b
  case neg =>
    have := ADClipSparse.bound data lt sh ne inside (by omega) six
    omega
  have size : (occupied H).card ≤ k+87 := by
    have sub : occupied H ⊆ board 87 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  have balance := paid data lt sh ne
  have budget : (∑ u ∈ orders H a b, bill u) ≤ 1+2 := by omega
  have two : 2 ≤ ∑ u ∈ orders H a b, bill u := by
    have h6 : bill 6 = 2 := by decide +kernel
    have h := single_le_sum (f := bill) (fun _ _ => Nat.zero_le _) six
    omega
  have noBan : ∀ S ∈ H, ∀ r p b', Outer S a b r p b' → 0 ≤ (b-a).natAbs/r*p :=
    fun _ _ _ _ _ _ => Nat.zero_le _
  have init := ADClipEleven.clipped 1 0 data lt six budget inside sh ne noBan start (.inr rfl) size
  have few : H.card ≤ 9 := by
    by_cases gap : (b-a).natAbs ∈ special
    · exact ADClipMarks.bound data lt sh gap six (by omega) (ADClipEleven.support six budget)
    have cap := other _ (ADClipLow.gap_mem data lt inside ne) (order_dvd six) gap
    have := local_bound 1 0 data lt six budget inside sh ne noBan cap (.inl (by omega)) (by omega)
    omega
  have ban : ∀ S ∈ H, ∀ r p b', Outer S a b r p b' → 4 ≤ (b-a).natAbs/r*p := by
    intro S hs r p b' out
    exact high_order data lt sh (by omega) hs out
  have last := ADClipEleven.clipped 1 4 data lt six budget inside sh ne ban finish (.inl (by omega)) (by omega)
  omega

theorem seven (w : Witness F n c B) (hn : 10 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-7) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check 10 (by decide) le_rfl)
  rwa [show n-10+3 = n-7 by omega] at p

theorem six (w : Witness F n c B) (hn : 9 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-6) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check 9 le_rfl (by decide))
  rwa [show n-9+3 = n-6 by omega] at p

end
end Conjectures.Erdos272.Middle.ADClipTight

