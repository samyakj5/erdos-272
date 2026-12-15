module

public import LeanNext.TripleCases
public import LeanNext.TripleAdjust
public import LeanNext.TriplePerimeter
public import LeanNext.TripleSixty

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal and eq:pairs-fee.
In the case of exactly two central contacts, compare their two gaps.
No ordinary interval shorter than either gap can be central. At steps
two through four, each admissible central progression is charged to
one of the two pairs. Three or more contacts pay via the exterior
rectangle alone. This closes 58, 59 and 61. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleGaps
open Finset WorstPoint
open TripleInner (lost)
open TripleCases (Several gain)
open TripleReserve (Combined deficit loss)
open TripleAdjust (charge Estimate)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y S : Block} {c u : ℤ} {n m : ℕ}
variable {e f : ℤ × ℤ}

private theorem four (n : ℕ) (F : Family) :
    deficit n F 4 = deficit n F 3 + loss n F 4 := by
  change (∑ d ∈ Icc 1 (3+1), loss n F d) = _
  rw [sum_Icc_succ_top (by decide),deficit]

private theorem width {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S) (h : m ≤ (y-x).natAbs) :
    m ≤ (hi S-lo S).natAbs ∧ ((hi S-lo S).natAbs = m → lo S = min x y) := by
  have l := lo_le hx
  have r := le_hi hx
  have t := lo_le hy
  have b := le_hi hy
  omega

private theorem bound_length (he : TripleContacts.mark (TripleInner.core n) e) :
    (e.2-e.1).natAbs ∈ Icc 1 (n-25) := by
  have x := mem_Icc.mp he.1
  have y := mem_Icc.mp he.2.1
  have ne := he.2.2
  exact mem_Icc.mpr (by omega)

private theorem ordinary_price (w : Witness F n c W) (hn : 58 ≤ n) (hu : n ≤ 71)
    (fixed : ∀ S ∈ regular F, S ⊆ TripleInner.core n → TripleSteps.hits {e,f} S)
    (hm : m ≤ 7) (he : m ≤ (e.2-e.1).natAbs) (hf : m ≤ (f.2-f.1).natAbs) :
    (ordinary F).card + min 144 (6*lost F n + charge m) ≤ TripleEnd.stepCost (n-1) 1 + 3 := by
  have rule (S : Block) (hs : S ∈ ordinary F) (sub : S ⊆ TripleInner.core n) :
      m ≤ (hi S-lo S).natAbs ∧ ((hi S-lo S).natAbs = m →
        lo S = min e.1 e.2 ∨ lo S = min f.1 f.2) := by
    obtain ⟨p,hp,hx,hy,_⟩ := fixed S (mem_byStep.mp hs).1 sub
    rw [mem_insert,mem_singleton] at hp
    rcases hp with hp|hp
    · subst p
      have z := width hx hy he
      exact ⟨z.1,fun h => .inl (z.2 h)⟩
    subst p
    have z := width hx hy hf
    exact ⟨z.1,fun h => .inr (z.2 h)⟩
  unfold charge
  split
  next h =>
    subst m
    exact TriplePerimeter.four w hn hu (x := min e.1 e.2) (y := min f.1 f.2)
      (fun S hs sub => (rule S hs sub).1) (fun S hs sub => (rule S hs sub).2)
  exact TriplePerimeter.two w hn hu hm (fun S hs sub => (rule S hs sub).1)

set_option maxHeartbeats 1400000 in
private theorem two (w : Witness F n c W) (hn : 58 ≤ n) (hu : n ≤ 61)
    (fit : Estimate n) (rows : Several n F {e,f}) (count : ({e,f} : Finset (ℤ × ℤ)).card = 2) :
    Combined n F 4 (2*n+7) := by
  have top : n ≤ 71 := by omega
  have len := bound_length (rows.points e (by simp))
  have wid := bound_length (rows.points f (by simp))
  have pay := fit _ len _ wid
  have holes := ordinary_price w hn top rows.hits
    (min_le_left 7 (min (e.2-e.1).natAbs (f.2-f.1).natAbs))
    ((min_le_right ..).trans (min_le_left ..)) ((min_le_right ..).trans (min_le_right ..))
  have h2 := TripleInnerPair.price w hn top (d := 2) (by decide) rows.hits
  have h3 := TripleInnerPair.price w hn top (d := 3) (by decide) rows.hits
  have h4 := TripleInnerPair.price w hn top (d := 4) (by decide) rows.hits
  have cost := rows.cost
  rw [count,gain] at cost
  rw [Combined,four,TripleCases.three]
  unfold loss
  omega

theorem combined (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 58 ≤ n) (hu : n ≤ 61)
    (fit : Estimate n) : Combined n F 4 (2*n+7) := by
  have top : n ≤ 71 := by omega
  rcases TripleCases.release w r hh hk hn top with full|⟨K,rows⟩
  · rw [Combined,four]
    unfold Combined at full
    omega
  by_cases count : K.card = 2
  · obtain ⟨p,q,_,shape⟩ := card_eq_two.mp count
    subst K
    exact two w hn hu fit rows count
  have several := rows.count
  have repeated := Nat.mul_le_mul_right (gain F n) (by omega : 3 ≤ K.card)
  have holes := TriplePerimeter.many w hn top
  have bound := (Nat.add_le_add_left repeated ((crooked F).card + (tiny F).card)).trans rows.cost
  unfold gain at bound
  rw [Combined,four,TripleCases.three]
  omega

theorem equal_three (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 58 ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n := by
  by_cases high : 62 ≤ n
  · exact TripleSixty.equal_three w r hh hk high hu
  by_cases sixty : n = 60
  · exact TripleSixty.small w r hh hk (by omega) (by omega) (by omega)
  have final : n = 58 ∨ n = 59 ∨ n = 61 := by omega
  have bill := combined w r hh hk hn (by omega)
  rcases final with rfl|rfl|rfl
  · exact TripleReserve.from_test w r hh hk (by decide) (bill TripleAdjust.ok58) TripleAdjust.paid58
  · exact TripleReserve.from_test w r hh hk (by decide) (bill TripleAdjust.ok59) TripleAdjust.paid59
  exact TripleReserve.from_test w r hh hk (by decide) (bill TripleAdjust.ok61) TripleAdjust.paid61

end
end Conjectures.Erdos272.Middle.TripleGaps
