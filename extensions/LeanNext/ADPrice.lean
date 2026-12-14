module

public import LeanNext.PriceLink

/-! paper/tex/pairs.tex, Lemmas lem:pairs-clipped and lem:pairs-size.
Count each exterior extension by its order and its prime immediately,
before charging positions on the board. Averaging this estimate with
the occupied-position estimate leaves a single sum over the divisors
of the distance between the two anchors. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADPrice
open Finset WorstPoint CoverGraph PriceLink PairRay
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B : Block} {n k j : ℕ} {x y c : ℤ}

theorem side_slots (hf : Good G) (lt : x < y) (b : Bool) :
    (outsiders G x y b).card ≤ ∑ u ∈ orders G x y, u.primeFactors.card := by
  let D := orders G x y
  let g := (y-x).natAbs
  let C := fun i => exts G x y (g/i) b
  have hg : g ≠ 0 := by unfold g; omega
  have cover : (outsiders G x y b).card ≤ ∑ i ∈ levels D g, (C i).card := by
    apply count_cover C
    intro S hs
    obtain ⟨hS,r,p,ha⟩ := mem_filter.mp hs
    have level : g/r ∈ levels D g := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd ha.dv,hg⟩,⟨p,ha.index hS lt⟩⟩
    refine ⟨g/r,level,mem_filter.mpr ⟨hS,p,?_⟩⟩
    rw [Nat.div_div_self ha.dv hg]
    exact ha
  have local_cost : (∑ i ∈ levels D g, (C i).card) ≤
      ∑ i ∈ levels D g, (extensions D g i).card :=
    sum_le_sum fun _ hi => extension_bound hf lt (mem_filter.mp hi).1 b
  exact cover.trans (local_cost.trans (extension_sum D g))

theorem raw (data : ClassData G x y k) (lt : x < y) (sh : Shared G) :
    G.card ≤ debit G x y := by
  let holes := G.filter (fun S => ∃ r, Hole S x y r)
  have cover : G.card ≤ holes.card + (outsiders G x y false ∪ outsiders G x y true).card := by
    apply count_union
    intro S hs
    have bad : ¬ AP (PairRay.reach S x y) := by
      have eq : PairRay.reach S x y = S := by
        unfold PairRay.reach
        apply filter_true_of_mem
        intro z hz
        obtain ⟨T,ht,st,hzt⟩ := sh S hs z hz
        exact ⟨S ∩ T,inter_subset_left,data.good hs ht st,
          mem_inter.mpr ⟨data.left hs,data.left ht⟩,mem_inter.mpr ⟨data.right hs,data.right ht⟩,
          mem_inter.mpr ⟨hz,hzt⟩⟩
      rw [eq]
      exact data.bad S hs
    rcases certificates lt (data.left hs) (data.right hs) bad with h|⟨r,p,b,h⟩
    · exact .inl (mem_filter.mpr ⟨hs,h⟩)
    right
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,r,p,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hs,r,p,h⟩)
  have union := card_union_le (outsiders G x y false) (outsiders G x y true)
  have interior : holes.card ≤ ∑ u ∈ orders G x y, (charges u).card := hole_count data.good lt
  have left := side_slots data.good lt false
  have right := side_slots data.good lt true
  rw [debit,sum_add_distrib,← mul_sum]
  omega

def weight (u : ℕ) := 2*((charges u).card + 2*u.primeFactors.card) - u.totient

def priceAt (g : ℕ) := ∑ u ∈ g.divisors, weight u

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem low : ∀ g ∈ range 82, priceAt g ≤ 47 := by decide +kernel
theorem high : ∀ i ∈ range 81, priceAt (82+i) ≤ 47 := by decide +kernel

end

theorem verified (h : j ≤ 162) : priceAt j ≤ 47 := by
  by_cases small : j < 82
  · exact low j (mem_range.mpr small)
  have := high (j-82) (mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le (by omega : 82 ≤ j)] at this

theorem double_cost (G : Family) (gap : (y-x).natAbs ≤ 162) :
    2*debit G x y ≤ credit G x y + 47 := by
  have comp := sum_le_sum (s := orders G x y) (fun u _ =>
    show 2*((charges u).card + 2*u.primeFactors.card) ≤ u.totient + weight u by
      unfold weight; omega)
  rw [← mul_sum,sum_add_distrib (f := Nat.totient) (g := weight)] at comp
  have sub : orders G x y ⊆ (y-x).natAbs.divisors := filter_subset ..
  have cost : (∑ u ∈ orders G x y, weight u) ≤ 47 :=
    (sum_le_sum_of_subset sub).trans (verified gap)
  unfold debit credit
  omega

/-- The raw and occupied costs apply simultaneously after peeling. -/
theorem shared_cost (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (ne : G.Nonempty) (gap : (y-x).natAbs ≤ 162) :
    2*G.card ≤ (occupied G).card + 45 := by
  have first := raw data lt sh
  have second := data.balance lt sh ne
  have third := double_cost G gap
  omega

theorem check (size : 44 ≤ k) : CoreCheck 163 k (k-8) := by
  intro H a b lt inside data sh three _ volume _ _
  have ne : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨S,hs⟩ := ne
  have := mem_board.mp (inside hs (data.left hs))
  have := mem_board.mp (inside hs (data.right hs))
  have cost := shared_cost data lt sh ⟨S,hs⟩ (by omega)
  omega

/-- A price valid for all deleted sets in the three graph alternatives. -/
theorem cap (w : Witness F n c B) (hn : 44 ≤ B.card) (hu : n ≤ 163) :
    Price ((board n).erase c) (avoidRows F c) (n-8) := by
  have hn' := hn.trans (card_le_card (w.inside (mem_avoids.mp w.misses).1))
  rw [card_board] at hn'
  have proof := price_of_check w hn hu (check le_rfl)
  rwa [show n-44+(44-8) = n-8 by omega] at proof

end
end Conjectures.Erdos272.Middle.ADPrice
