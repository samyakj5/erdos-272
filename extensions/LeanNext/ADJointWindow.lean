module

public import LeanNext.ADCommonPrice

/-!
paper/tex/pairs.tex, Proposition prop:pairs-long and (eq:pairs-window).
Keep the positions of both active intervals fixed while varying how
much of the right interval is visible to a through row.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointWindow
open Finset ReserveGrid PairWindow
open StarIntervalTable (fastSame fastRect)
open ADMixedOne (gain loss)
open scoped BigOperators Classical
noncomputable section

variable {N h b d L R t u x : ℕ} {α p q β : ℤ} {B : Finset ℕ}

/-- The first inequality covers an empty through grid. For a visitor,
the left interval cancels and the cross-pairs remaining in the suffix
have right endpoint in (y+v,y+b]. -/
def Net (x a y b u : ℕ) : Prop :=
  115*((a+1)*(b+1)) ≤ 100*(fastSame x a + fastSame y b + fastRect x a y b) + u ∧
  ∀ v ≤ b, 115*((a+1)*(b+1)) + gain a v + 100*fastSame y v ≤
    100*(fastSame y b + fastRect x a (y+v) (b-v)) + loss a v + u

private theorem same_eq (hx : x+b ≤ 574) :
    fastSame x b = StarInterval.same x b := by
  rw [fastSame, ADCommon.fast_eq hx hx, StarInterval.same]

private theorem cutting (x a y : ℕ) {v : ℕ} (hv : v ≤ b) :
    StarInterval.rectangle x a y b = StarInterval.rectangle x a y v +
      StarInterval.rectangle x a (y+v) (b-v) := by
  have hh := ADCommon.cut x a y (show b-v ≤ b by omega)
  rwa [show b-(b-v) = v by omega] at hh

set_option maxHeartbeats 1000000 in
private theorem visible {l r : ℕ} (win : Feasible h R α p q β p)
    (hw : R ≤ N) (small : N ≤ 298)
    (net : Net (α-1).toNat (p-α).toNat q.toNat (β-q).toNat u)
    (hr : p ≤ (r:ℤ)) (hb : (r:ℤ) ≤ β) (hl : l+r ≤ N) :
    throughTerm 115 p (active α p q β) l r ≤
      (u : ℤ) - (StarWidths.volume 115 (p-α).toNat (β-q).toNat -
        100 * (primitiveCount (active α p q β) : ℤ)) := by
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  have hv : ((r:ℤ)-q).toNat ≤ (β-q).toNat := by omega
  have hx : (α-1).toNat + (p-α).toNat ≤ 574 := by omega
  have hy : q.toNat + (β-q).toNat ≤ 574 := by omega
  have hv' : q.toNat + ((r:ℤ)-q).toNat ≤ 574 := by omega
  have hz : q.toNat + ((r:ℤ)-q).toNat + ((β-q).toNat - ((r:ℤ)-q).toNat) ≤ 574 := by
    omega
  have hc := net.2 _ hv
  rw [same_eq hv', same_eq hy, ADCommon.fast_eq hx hz] at hc
  have cut := cutting (α-1).toNat (p-α).toNat q.toNat hv
  have full := StarInterval.active_exact h1 h2 h3 h4
  have part := StarInterval.clipped_exact h1 h2 h3 h4 hr
  rw [min_eq_right hb] at part
  have cells := StarWidths.through_cells (l := l) (a := (p-α).toNat) (by omega) hr
  have fee := ADMixedOne.rectangle (l := l) (r := r) (a := (p-α).toNat)
    (v := ((r:ℤ)-q).toNat) (hl.trans small) (by omega)
  unfold throughTerm StarWidths.volume
  omega

set_option maxHeartbeats 1000000 in
theorem certified (win : Feasible h R α p q β p) (hw : L+R ≤ N) (small : N ≤ 298)
    (net : Net (α-1).toNat (p-α).toNat q.toNat (β-q).toNat
      (t + 15*(PairCells.shortCells p q h).card)) :
    corrected 115 h d L B α p q β p ≤ (t : ℤ) := by
  let X := active α p q β
  let U := StarWidths.volume 115 (p-α).toNat (β-q).toNat - 100 * (primitiveCount X : ℤ)
  let P : ℤ := ((t + 15*(PairCells.shortCells p q h).card : ℕ) : ℤ)
  have h1 := win.pos
  have h2 := win.lower
  have h3 := win.middle
  have h4 := win.upper
  have h5 := win.bound
  have hU : U ≤ P := by
    have hx : (α-1).toNat + (p-α).toNat ≤ 574 := by omega
    have hy : q.toNat + (β-q).toNat ≤ 574 := by omega
    have full := StarInterval.active_exact h1 h2 h3 h4
    have hc := net.1
    rw [same_eq hx, same_eq hy, ADCommon.fast_eq hx hy] at hc
    unfold U X P StarWidths.volume
    omega
  have hmax : throughMax 115 L p β X ≤ (P-U).toNat := by
    refine Finset.sup_le fun z hz => ?_
    obtain ⟨hl,hr⟩ := mem_product.mp hz
    have hl' := (mem_Icc.mp hl).2
    obtain ⟨ht,hb⟩ := mem_Icc.mp hr
    exact Int.toNat_le_toNat (visible (l := z.1) (r := z.2) win
      (by omega) small net (by omega) (by omega) (by omega))
  have hv : awayTerm 115 h d B α p q β ≤ U - 15*(PairCells.shortCells p q h).card := by
    have rect : (ReserveGrid.rect α p q β).card = ((p-α).toNat+1)*((β-q).toNat+1) := by
      rw [ReserveGrid.rect,card_product,Int.card_Icc,Int.card_Icc]
      congr 1 <;> omega
    have hs : (PairCells.creditsAt p q h B d).card ≤ (PairCells.shortCells p q h).card :=
      card_le_card (filter_subset ..)
    unfold U X StarWidths.volume awayTerm
    rw [rect]
    omega
  change awayTerm 115 h d B α p q β + (throughMax 115 L p β X : ℤ) ≤ _
  unfold P at hU hmax
  omega

end
end Conjectures.Erdos272.Middle.ADJointWindow
