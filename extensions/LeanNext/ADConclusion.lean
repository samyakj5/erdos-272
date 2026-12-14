module

public import LeanNext.ADCoreBudget
public import LeanNext.ADCoreGeometry
public import LeanNext.ADParity
public import LeanNext.ADParityScore
public import LeanNext.ADOrdinaryScore

/-! paper/tex/pairs.tex, Proposition prop:pairs-long. The full high
interval for the last forty sizes. If a step-two avoider occurs,
its omitted points already give the extra nonedges. Otherwise all
regular avoiding rows are intervals and one can balance the common
interval against the two extensions of a single deepest row. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADConclusion
open Finset WorstPoint CoverGraph UnequalOpenings
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B H K S Y : Block} {n p b : ℕ} {c u : ℤ}

theorem intervals (w : Witness F n c B) (tall : n ≤ 3*(B.card-1))
    (none : ¬ ∃ S ∈ avoids (regular F) c, step S = 2) :
    (avoids (regular F) c).card ≤ (avoids (ordinary F) c).card + 0 := by
  rw [Nat.add_zero]
  apply card_le_card
  intro S hs
  obtain ⟨hr,hc⟩ := mem_avoids.mp hs
  have hf := regular_sub _ hr
  have sz := w.lower S (mem_avoids.mpr ⟨hf,hc⟩)
  have line := (mem_regular.mp hr).2.1.line
  have pos := line.pos
  have width := (line.bounds (w.inside hf)).2.2
  have notTwo : step S ≠ 2 := fun he => none ⟨S,hs,he⟩
  have one : step S = 1 := by
    by_contra ne
    have := Nat.mul_le_mul (show B.card-1 ≤ S.card-1 by omega) (show 3 ≤ step S by omega)
    omega
  exact mem_avoids.mpr ⟨mem_byStep.mpr ⟨hr,one⟩,hc⟩

theorem parity (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) (hs : S ∈ avoids (regular F) c) (hd : step S = 2) :
    F.card ≤ szabo n := by
  by_contra! big
  obtain ⟨M,len,size,shift⟩ := ADCoreGeometry.parameters w f
  obtain ⟨_,ext,wide,_⟩ := ADCoreBudget.position w f r hk hn hu tall big
  obtain ⟨E,sub,touch,absent,saved⟩ := ADParity.parity_strong w f hs hd
  rw [size] at saved
  have extra : ADCoreDeficit.Extra F n c H K E := ⟨sub,touch,absent⟩
  have other := UnequalHigh.directed w (by omega)
  have need := ADCoreBudget.necessary w f r hk hn hu tall extra other big
  have room := f.room w
  have rows := OpeningRectangle.bound w f.bounds room.2.2.1 room.2.2.2.1
  rw [shift,sq,mul_assoc 2 p b] at rows
  have small := (ADCoreBudget.verified hn hu tall (HeightConclusion.height w big)).2
  have paid := ADParityScore.score_wide hn len room.2.1 (by omega) wide tall small
  dsimp only at need paid
  omega

theorem ordinary_case (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) (none : ¬ ∃ S ∈ avoids (regular F) c, step S = 2) :
    F.card ≤ szabo n := by
  by_contra! big
  obtain ⟨M,len,size,shift⟩ := ADCoreGeometry.parameters w f
  obtain ⟨hp,ext,wide,wider⟩ := ADCoreBudget.position w f r hk hn hu tall big
  obtain ⟨a,E,ha,left,right,extra,saved,rows⟩ := ADCoreGeometry.simultaneous w f size shift big
  have other := intervals w (by omega) none
  have need := ADCoreBudget.necessary w f r hk hn hu tall extra other big
  have paid := ADOrdinaryScore.score hn hu len hp (f.room w).2.1 ext wide wider tall ha left right
  dsimp only at need paid rows
  rw [mul_assoc 2 p b] at rows
  omega

theorem right_bound (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card)
    (right : ReserveGrid.Right F c) : F.card ≤ szabo n := by
  by_cases ne : (avoids (ordinary F) c).Nonempty
  · obtain ⟨H,K,p,b,f⟩ := UnequalOpenings.choose w ne (UnequalCentre.ordinary_right right)
    by_cases pair : ∃ S ∈ avoids (regular F) c, step S = 2
    · obtain ⟨S,hs,hd⟩ := pair
      exact parity w f r hk hn hu tall hs hd
    exact ordinary_case w f r hk hn hu tall pair
  exact UnequalCentre.no_ordinary w r hk (by omega) hu tall ne

/-- No restriction on the position, the graph, or the avoiding
progressions. The second witness has size three and the larger
minimum is at least two fifths of the board size. -/
theorem bound (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card) :
    F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact right_bound w r hk hn hu tall h
  have h' := right_bound (UnequalCentre.reverse_witness w) (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using tall) h
  rwa [reflect_card] at h'

end
end Conjectures.Erdos272.Middle.ADConclusion
