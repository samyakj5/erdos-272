module

public import LeanNext.AdaptiveStart
public import LeanNext.UnequalSmallStart

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two and
the first case of Lemma lem:pairs-graph. The first avoidance height
and the latest ordinary start exclude two initial regions before the
grid estimates are needed. We retain the exact charge on n−1 positions. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.AdaptiveBase
open Finset WorstPoint CoverGraph UnequalHigh
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B H K Y : Block} {n p b : ℕ} {c u : ℤ}

/-- Twice the comparison, with the estimate from early_at left
undivided. The factor 20 pays for the two boundary lists together. -/
def test (n h a l : ℕ) : Bool :=
  decide (22*(1+lowBound n+evenAllowance n h) + 16*(n-1) +
    a*(2*n+1) + 20*(n-1-h-l+a) ≤
    22*(n+(n-1)/4) + 2*pairCount (n-1-h) + 2*a*(h+l) + a*a)

theorem checked : ∀ n ∈ Icc 260 299,
    ∀ h ∈ Icc (UnequalGap.floorHeight n) (n/2+1),
      test n h 12 0 = true ∧ test n h 16 20 = true := by
  set_option maxHeartbeats 8000000 in
    set_option maxRecDepth 6000 in decide +kernel

/-- Necessary restrictions on the latest start in a counterexample.
The frame is already oriented so that ordinary avoiders lie to the
right of the chosen centre. -/
theorem bound (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) (big : szabo n < F.card) :
    12 < p ∧ (16 < p ∨ (c-1).toNat < 20) ∧
      (c-1).toNat < p+UnequalSmallStart.gap n := by
  have start : (c-1).toNat < p+UnequalSmallStart.gap n := by
    by_contra! small
    exact big.not_ge (UnequalSmallStart.bound w f r hk hn hu tall small)
  have low : (avoidRows F c).card ≤ lowBound n := by
    by_contra! large
    exact big.not_ge (UnequalGap.large_graph w r hk (by omega) hu tall large)
  have cap : B.card ≤ n/2+1 := by
    have := HeightConclusion.height w big
    omega
  have price := UnequalSmallStart.charge w f r hk
  have used := f.openings w
  have even := directed w (by omega)
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo at big
  have exclude {a l : ℕ} (check : test n B.card a l = true)
      (hl : l ≤ (c-1).toNat) (room : a+B.card+l ≤ n) : a < p := by
    by_contra! hp
    obtain ⟨count,ends⟩ := AdaptiveStart.early_at w f hp hl room
    unfold test at check
    have compare := of_decide_eq_true check
    rw [pair_eq] at compare
    omega
  obtain ⟨first,second⟩ := checked n (mem_Icc.mpr ⟨hn,hu⟩) B.card
    (mem_Icc.mpr ⟨by unfold UnequalGap.floorHeight; omega,cap⟩)
  refine ⟨exclude first (Nat.zero_le _) (by omega),?_,start⟩
  by_cases left : 20 ≤ (c-1).toNat
  · exact Or.inl (exclude second left (by omega))
  exact Or.inr (by omega)

end
end Conjectures.Erdos272.Middle.AdaptiveBase
