module

public import LeanNext.TripleTinyCost
public import LeanNext.TripleGaps

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal. Remove every
short central pair when the central list has size one or two and
all its gaps are at most six. Only those remaining can pay at larger
steps. This combines the estimates on 52 to 57 and the earlier range. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleFinish
open Finset WorstPoint
open TripleTolls (Record Close)
open TripleTinyIntervals (gap)
open TripleTinyRates (credit credits)
open TripleTinyNumbers (request)
open TripleReserve (Combined)
open scoped Classical
noncomputable section

variable {F : Family} {W Y : Block} {n j : ℕ} {c u : ℤ} {P K : Pool}

private theorem from_rates (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (rows : Record F n P K) (hj : j ≤ 2) (table : Combined n F 6 (request n j))
    (scheme : j = 0 ∨ j = K.card ∧ Close K) : F.card ≤ szabo n := by
  rcases scheme with none|⟨count,near⟩
  · subst j
    refine TripleTinyNumbers.finish w hn hu hj (P := P) rows.size ?_ table
    intro d _ S hs
    exact rows.hit S (step_sub Subset.rfl d (mem_filter.mp hs).1)
  have small : (P \ K).card ≤ 7-j := by
    rw [card_sdiff_of_subset rows.sub,count]
    exact Nat.sub_le_sub_right rows.size _
  exact TripleTinyNumbers.finish w hn hu hj small (TripleTolls.remove rows.hit near) table

theorem tiny_range (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 52 ≤ n) (hu : n ≤ 57) :
    F.card ≤ szabo n := by
  obtain ⟨P,K,rows⟩ := TripleTolls.contacts_exist w r hh hk hn hu
  by_cases one : K.card = 1
  · obtain ⟨e,shape⟩ := card_eq_one.mp one
    subst K
    refine from_rates (j := TripleTinyRates.credit (TripleTinyIntervals.gap e)) w hn hu rows ?_ (TripleTinyCost.one w hn hu rows) ?_
    · unfold TripleTinyRates.credit
      split <;> decide
    unfold TripleTinyRates.credit
    split
    next h =>
      refine .inr ⟨one.symm,?_⟩
      intro p hp
      rw [mem_singleton] at hp
      subst p
      exact h
    exact .inl rfl
  by_cases two : K.card = 2
  · obtain ⟨e,f,_,shape⟩ := card_eq_two.mp two
    subst K
    refine from_rates (j := TripleTinyRates.credits (TripleTinyIntervals.gap e) (TripleTinyIntervals.gap f)) w hn hu rows ?_
      (TripleTinyCost.two w hn hu rows two) ?_
    · unfold TripleTinyRates.credits
      split <;> decide
    unfold TripleTinyRates.credits
    split
    next h =>
      refine .inr ⟨two.symm,?_⟩
      intro p hp
      rw [mem_insert,mem_singleton] at hp
      rcases hp with hp|hp
      · subst p
        exact h.1
      subst p
      exact h.2
    exact .inl rfl
  exact from_rates (j := 0) w hn hu rows (by decide)
    (TripleTinyCost.other w hn hu rows (by omega)) (.inl rfl)

theorem equal_three (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 52 ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n := by
  by_cases high : 58 ≤ n
  · exact TripleGaps.equal_three w r hh hk high hu
  exact tiny_range w r hh hk hn (by omega)

end
end Conjectures.Erdos272.Middle.TripleFinish
