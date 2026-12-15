module

public import LeanNext.StarLow
public import LeanNext.StarWindowScan

/-!
The exact window comparison in the small-board star calculation.
Use the actual left endpoint of the through grid, and charge the
primitive overlap at j = max(q,r). At j = q the second interval is
empty, including when the through grid stops strictly before q.
The empty through grid is paid by the initial offset of the scan.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarLowWindow
open ReserveGrid PairWindow StarWindowGrid StarWindowScan
noncomputable section

variable {W w m h l r b E cap : ℕ} {α p q β : ℤ} {T : Cap} {B : StarLow.Sheet}

open StarInterval StarIntervalTable in
private theorem fast_eq {x a y t : ℕ} (hx : x+a ≤ 574) (hy : y+t ≤ 574) :
    fastRect x a y t = rectangle x a y t := by
  have h1 : x ≤ 574 := by omega
  have h2 : y ≤ 574 := by omega
  rw [fastRect, Plane.verified Plane.checked hx hy, Plane.verified Plane.checked h1 h2,
    Plane.verified Plane.checked h1 hy, Plane.verified Plane.checked hx h2]
  rfl

open StarInterval StarIntervalTable in
private theorem fastSame_eq {x t : ℕ} (hx : x+t ≤ 574) : fastSame x t = same x t := by
  rw [fastSame, fast_eq hx hx, same]

private theorem active_eq (ha : 1 ≤ α) (hp : α ≤ p) (hq : p < q)
    (high : q ≤ (↑(174:ℕ):ℤ)) (hb : b ≤ 174) (he : b-q.toNat = (β-q).toNat) :
    StarWindowScan.active α.toNat p.toNat q.toNat b = StarLow.activeCount α p q β := by
  unfold StarWindowScan.active StarLow.activeCount
  rw [fastSame_eq (by omega),fastSame_eq (by omega),fast_eq (by omega) (by omega),
    show α.toNat-1 = (α-1).toNat by omega,show p.toNat-α.toNat = (p-α).toNat by omega,he]

private theorem rootReady : StarIntervalTable.RootReady StarEntries.N StarEntries.roots :=
  fun r hr => StarEntries.Cert.allPrimitive r (Nat.zero_le r) (Nat.lt_succ_of_le hr)

open StarInterval in
private theorem side (hl : l ≤ 574) : Plane.atCell l l / 2 = same 0 l := by
  rw [Plane.verified Plane.checked hl hl, same, rectangle_eq]
  simp only [Plane.pref, ordered, stripe, Nat.zero_add]

private theorem root_eq (hw : w ≤ 174) (hlr : l+r ≤ w) :
    StarEntries.D.root l r = StarInterval.rootPrice w l r := by
  have hl : l ≤ 574 := by omega
  have hr : r ≤ 574 := by omega
  change StarIntervalTable.packedRoot StarEntries.roots l r = _
  rw [StarInterval.rootPrice,ite_eq_left hlr]
  change _ = StarInterval.same 0 l + StarInterval.same 0 r + Plane.pref l r
  rw [StarIntervalTable.packedRoot_eq rootReady l r (show l+r ≤ 174 by omega),
    StarIntervalTable.root,side hl,side hr,Plane.verified Plane.checked hl hr]

private theorem through (hw : w ≤ 174) (hlr : l+r ≤ w)
    (hp : 1 ≤ p) (hq : p < q) (high : q ≤ (↑(174:ℕ):ℤ)) (hr : p ≤ (r:ℤ)) :
    StarLow.root 105 w l r p + (StarSplit.offset : ℤ) ≤
      (StarEntries.hull.clip (p.toNat-1)
        (StarWindowScan.index p.toNat q.toNat (max q.toNat r)) : ℤ) := by
  have hv : 0 < StarWindowScan.index p.toNat q.toNat (max q.toNat r) →
      p.toNat-1 + StarWindowScan.index p.toNat q.toNat (max q.toNat r) + 2 ≤ r := by
    unfold StarWindowScan.index
    split_ifs <;> omega
  have price := StarSplit.clipped_root (N := 174) (a := p.toNat-1) (l := l) (r := r)
    (D := StarEntries.D) (H := StarEntries.hull)
    StarEntries.Cert.allSupporting StarEntries.Cert.allClips (by omega) (by omega) (by omega) hv
  rw [root_eq hw hlr] at price
  unfold StarLow.root
  rw [show (p-1).toNat = p.toNat-1 by omega,← Nat.cast_mul]
  omega

private theorem pay (ha : 1 ≤ α) (hp : α ≤ p) (hq : p < q) (hb : q ≤ β)
    (high : β ≤ (↑(174:ℕ):ℤ))
    (price : 105*((p.toNat-α.toNat+1)*(β.toNat-q.toNat+1))+E ≤
      StarSplit.offset + 100*StarWindowScan.active α.toNat p.toNat q.toNat β.toNat + cap) :
    StarLow.visitor 105 m 0 α p q β + (E:ℤ) ≤ (StarSplit.offset:ℤ) + cap := by
  have hit := active_eq (β := β) (b := β.toNat) ha hp hq (by omega) (by omega) (by omega)
  rw [hit,show p.toNat-α.toNat = (p-α).toNat by omega,
    show β.toNat-q.toNat = (β-q).toNat by omega] at price
  have nonneg := mul_nonneg (show (0:ℤ) ≤ (↑(105:ℕ):ℤ)-100 by omega)
    (Int.natCast_nonneg (StarLow.shorts m p q))
  unfold StarLow.visitor StarWidths.volume
  rw [← Nat.cast_mul]
  omega

set_option maxHeartbeats 1000000 in
theorem window (top : W ≤ 174) (mon : StarSplit.Pass (monoAt T W) 1 (W+1))
    (scan : StarSplit.Pass (StarWindowScan.row T W) 1 W)
    (hw : w ≤ W) (hm : 3 ≤ m) (hh : 1 ≤ h) (feas : Feasible m w α p q β p)
    (sep : (h:ℤ) ≤ q-p) :
    StarLow.WindowPrice 105 w w m 0 α p q β p (T w m h : ℤ) := by
  obtain ⟨ha,hp,_,_,hb,high,first,last⟩ := feas
  have hq : p < q := by omega
  obtain ⟨E,init,earned,price⟩ := StarWindowScan.bound (a := α.toNat) (p := p.toNat)
    (q := q.toNat) (b := β.toNat) scan (by omega) (by omega) (by omega) (by omega) (by omega)
  have mono := StarWindowGrid.mono (b := β.toNat) (m := m) (h := h)
    (s := min (q.toNat-α.toNat+1) (β.toNat-p.toNat+1)) (d := q.toNat-p.toNat)
    mon (by omega) (by omega) hw (by omega) (by omega) (by omega) hh (by omega) (by omega)
  have away := pay (m := m) ha hp hq hb (by omega) price
  constructor
  · omega
  intro l r _ hlr hr upper
  have earn := earned (max q.toNat r) (by omega) (by omega)
  have hit := active_eq (β := min β (r:ℤ)) (b := max q.toNat r)
    ha hp hq (by omega) (by omega) (by omega)
  rw [hit] at earn
  have root := through (hw.trans top) hlr (ha.trans hp) hq (by omega) hr
  omega

def splice (W : ℕ) (T : Cap) (B : StarLow.Sheet) : StarLow.Sheet :=
  { B with mixed := fun w m h =>
      if w ≤ W then min (T w m h) (B.mixed w m h) else B.mixed w m h }

theorem splice_certified (base : StarLow.Certified B) (hu : B.u = 105) (top : W ≤ 174)
    (mon : StarSplit.Pass (StarWindowGrid.monoAt T W) 1 (W+1))
    (scan : StarSplit.Pass (StarWindowScan.row T W) 1 W) :
    StarLow.Certified (splice W T B) := by
  refine ⟨base.weight,base.bare,base.pureFee,?_⟩
  intro w m h hw hm hh α p q β feas sep
  change StarLow.WindowPrice B.u w w m 0 α p q β p
    (↑(if w ≤ W then min (T w m h) (B.mixed w m h) else B.mixed w m h) : ℤ)
  have old := base.mixed w m h hw hm hh α p q β feas sep
  by_cases small : w ≤ W
  · rw [ite_eq_left small]
    rcases le_total (T w m h) (B.mixed w m h) with lower|lower
    · rw [min_eq_left lower,hu]
      exact window top mon scan small hm hh feas sep
    rw [min_eq_right lower]
    exact old
  rw [ite_eq_right small]
  exact old

end
end Conjectures.Erdos272.Middle.StarLowWindow
