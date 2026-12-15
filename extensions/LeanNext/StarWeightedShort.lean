module

public import LeanNext.StarWeightedClip
public import LeanNext.StarWeightedScan

/-!
Retain the short-cell deduction in the weighted window test.
The grid gives a price at any prescribed minimum gap. Charge a window
at its actual gap d, deduct its short triangle, then take a maximum
over h ≤ d < w. This order keeps the deduction valid when the actual
gap is larger than the minimum.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarWeightedShort
open ReserveGrid PairWindow StarWindowGrid
noncomputable section

variable {W u w m h d k b E cap : ℕ} {α p q β : ℤ} {T : Cap} {clip : ℕ → ℕ → ℕ}

/-- The excess weight on the short triangle for a gap of exactly d. -/
def discount (u m d : ℕ) : ℕ :=
  let z := m-1-d+1
  (u-100)*(z*(z-1)/2)

def prices (T : Cap) (u w m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, h => max (T w m h - discount u m h) (prices T u w m k (h+1))

def mixed (T : Cap) (u w m h : ℕ) := prices T u w m (w-h) h

private theorem lower (hh : h ≤ d) (hd : d < h+k) :
    T w m d - discount u m d ≤ prices T u w m k h := by
  induction k generalizing h with
  | zero => omega
  | succ k ih =>
    rw [prices]
    rcases eq_or_lt_of_le hh with he|he
    · rw [he]
      exact le_max_left _ _
    exact le_trans (ih (h := h+1) (by omega) (by omega)) (le_max_right _ _)

private theorem discount_eq (weight : 100 ≤ u) (hp : 1 ≤ p) (hq : p < q) :
    ((u:ℤ)-100) * (StarLow.shorts m p q : ℤ) =
      (discount u m (q.toNat-p.toNat) : ℤ) := by
  have cast : ((u-100:ℕ):ℤ) = (u:ℤ)-100 := by omega
  unfold discount StarLow.shorts
  rw [← cast,← Nat.cast_mul,Nat.choose_two_right,
    show (p+(m:ℤ)-1-q).toNat = m-1-(q.toNat-p.toNat) by omega]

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

private theorem pay (weight : 100 ≤ u) (ha : 1 ≤ α) (hp : α ≤ p) (hq : p < q) (hb : q ≤ β)
    (high : β ≤ (↑(174:ℕ):ℤ))
    (price : u*((p.toNat-α.toNat+1)*(β.toNat-q.toNat+1))+E ≤
      StarSplit.offset + 100*StarWindowScan.active α.toNat p.toNat q.toNat β.toNat + cap) :
    StarLow.visitor u m 0 α p q β + (E:ℤ) ≤ (StarSplit.offset:ℤ) + cap -
      (discount u m (q.toNat-p.toNat) : ℤ) := by
  have hit := active_eq (β := β) (b := β.toNat) ha hp hq (by omega) (by omega) (by omega)
  rw [hit,show p.toNat-α.toNat = (p-α).toNat by omega,
    show β.toNat-q.toNat = (β-q).toNat by omega] at price
  unfold StarLow.visitor StarWidths.volume
  rw [discount_eq weight (ha.trans hp) hq,← Nat.cast_mul]
  omega

set_option maxHeartbeats 1000000 in
theorem window (weight : 100 ≤ u) (top : W ≤ 174) (mon : StarSplit.Pass (monoAt T W) 1 (W+1))
    (clipOK : StarSplit.Pass (StarWeightedClip.row u W clip) 1 W)
    (scan : StarSplit.Pass (StarWeightedScan.row T W u clip) 1 W)
    (hw : w ≤ W) (hm : 3 ≤ m) (hh : 1 ≤ h) (feas : Feasible m w α p q β p)
    (sep : (h:ℤ) ≤ q-p) :
    StarLow.WindowPrice u w w m 0 α p q β p (mixed T u w m h : ℤ) := by
  obtain ⟨ha,hp,_,_,hb,high,first,last⟩ := feas
  have hq : p < q := by omega
  obtain ⟨E,init,earned,price⟩ := StarWeightedScan.bound (a := α.toNat) (p := p.toNat)
    (q := q.toNat) (b := β.toNat) scan (by omega) (by omega) (by omega) (by omega) (by omega)
  have mono := StarWindowGrid.mono (b := β.toNat) (m := m) (h := q.toNat-p.toNat)
    (s := min (q.toNat-α.toNat+1) (β.toNat-p.toNat+1)) (d := q.toNat-p.toNat)
    mon (by omega) (by omega) hw (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)
  have lift : T w m (q.toNat-p.toNat) - discount u m (q.toNat-p.toNat) ≤ mixed T u w m h :=
    lower (k := w-h) (h := h) (by omega) (by omega)
  have away := pay (m := m) weight ha hp hq hb (by omega) price
  constructor
  · omega
  intro l r _ hlr hr upper
  have earn := earned (max q.toNat r) (by omega) (by omega)
  have hit := active_eq (β := min β (r:ℤ)) (b := max q.toNat r)
    ha hp hq (by omega) (by omega) (by omega)
  rw [hit] at earn
  have root := StarWeightedClip.through top clipOK hw hlr (ha.trans hp) hq (by omega) hr
  omega

def sheet (W u : ℕ) (T : Cap) (bare pureFee : ℕ → ℕ) : StarLow.Sheet :=
  ⟨W,u,bare,pureFee,mixed T u⟩

theorem certified {bare pureFee : ℕ → ℕ} (weight : 100 ≤ u) (top : W ≤ 174)
    (bareOK : ∀ w l r : ℕ, w ≤ W → l+r ≤ w →
      (u:ℤ) * (StarLow.bareCells l r : ℤ) - 100 * (StarInterval.rootPrice w l r : ℤ) ≤ bare w)
    (pureOK : ∀ w l r : ℕ, w ≤ W → l+r ≤ w → 1 ≤ r → StarLow.root u w l r 1 ≤ pureFee w)
    (mon : StarSplit.Pass (StarWindowGrid.monoAt T W) 1 (W+1))
    (clipOK : StarSplit.Pass (StarWeightedClip.row u W clip) 1 W)
    (scan : StarSplit.Pass (StarWeightedScan.row T W u clip) 1 W) :
    StarLow.Certified (sheet W u T bare pureFee) := by
  refine ⟨weight,bareOK,pureOK,?_⟩
  intro w m h hw hm hh α p q β feas sep
  exact window weight top mon clipOK scan hw hm hh feas sep

end
end Conjectures.Erdos272.Middle.StarWeightedShort
