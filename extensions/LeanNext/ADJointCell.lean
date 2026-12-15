module

public import LeanNext.ADJointWindow

/-!
paper/tex/pairs.tex, Proposition prop:pairs-long and (eq:pairs-window).
For one placement first try the uniform bound on its two lengths.
If that fails, compare each visitor with the suffix bound before
computing the exact number of primitive pairs in that suffix.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointCell
open Finset PairWindow
open StarIntervalTable (scan scan_sound fastSame fastRect)
open ADMixedOne (gain loss)
open scoped BigOperators Classical
noncomputable section

variable {D : ADNarrow.Chart} {N h a b d L R t u v x y : ℕ}
  {α p q β : ℤ} {B : Finset ℕ}

def test (D : ADNarrow.Chart) (x a y b u : ℕ) : Bool :=
  decide (D.upper a b ≤ u) ||
    (decide (115*((a+1)*(b+1)) ≤ 100*(fastSame x a + fastSame y b + fastRect x a y b) + u) &&
    scan (fun v =>
      decide (115*((a+1)*(b+1)) + gain a v ≤
        100*StarIntervalTable.clipped D.grid a b (b-v) + loss a v + u) ||
      decide (115*((a+1)*(b+1)) + gain a v + 100*fastSame y v ≤
        100*(fastSame y b + fastRect x a (y+v) (b-v)) + loss a v + u)) (b+1))

/-- A suffix lower bound remains valid for each fixed placement.
The visible prefix can be empty, or can fill the whole right interval. -/
private theorem suffix (ready : ADCommonPrice.Ready D N) (gap : x+a < y)
    (span : y+b ≤ N) (hv : v ≤ b) :
    StarIntervalTable.clipped D.grid a b (b-v) + fastSame y v ≤
      fastSame y b + fastRect x a (y+v) (b-v) := by
  have right := ADCommon.within_le ready.grid span (show b-v ≤ b by omega)
  rw [show b-(b-v) = v by omega] at right
  have across := ADCommon.across_le ready.grid (show x+a < y+v by omega)
    (show y+v+(b-v) ≤ N by omega)
  have small := ready.grid.bound
  have hx : x+a ≤ 574 := by omega
  have hy : y+b ≤ 574 := by omega
  have hv' : y+v ≤ 574 := by omega
  have hz : y+v+(b-v) ≤ 574 := by omega
  unfold fastSame StarIntervalTable.clipped
  rw [ADCommon.fast_eq hv' hv', ADCommon.fast_eq hy hy, ADCommon.fast_eq hx hz]
  unfold StarInterval.same at right
  omega

theorem sound (ready : ADCommonPrice.Ready D N) (gap : x+a < y)
    (span : y+b ≤ N) (check : test D x a y b u = true) :
    D.upper a b ≤ u ∨ ADJointWindow.Net x a y b u := by
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at check
  rcases check with cheap | ⟨empty,rows⟩
  · exact .inl cheap
  refine .inr ⟨empty,?_⟩
  intro v hv
  have row := scan_sound rows (show v < b+1 by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at row
  rcases row with low | exactCount
  · have hs := suffix ready gap span hv
    omega
  exact exactCount

set_option maxHeartbeats 800000 in
theorem certified (ready : ADCommonPrice.Ready D N) (win : Feasible h R α p q β p)
    (hw : L+R ≤ N)
    (check : test D (α-1).toNat (p-α).toNat q.toNat (β-q).toNat u = true)
    (fit : u ≤ t + 15*(PairCells.shortCells p q h).card) :
    corrected 115 h d L B α p q β p ≤ (t : ℤ) := by
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  rcases sound ready (by omega) (by omega) check with cheap | ⟨empty,rows⟩
  · exact ADCommonPrice.certified ready win hw (cheap.trans fit)
  apply ADJointWindow.certified win hw ready.small
  constructor
  · omega
  intro v hv
  have row := rows v hv
  omega

end
end Conjectures.Erdos272.Middle.ADJointCell
