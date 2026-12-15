module

public import LeanNext.StarGapExtraBase
public import LeanNext.StarGapExtraScan
public import LeanNext.StarWeightedShort

/-!
Endpoint prices in the pivot comparison. For each fixed pair p,q
the window table ignores all short-cell savings. Apply them afterwards,
including any separately proved loss of credits. This allows the same
table to serve all pivot locations, grid steps and lists of blockers.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarGapExtra
open ReserveGrid PairWindow
open StarWeightedShort (discount)
noncomputable section

structure Ready (T : Raw) (W N : ℕ) (clip : StarWeightedClip.Clip) (S : StarLow.Sheet) : Prop where
  base : StarLow.Certified S
  size : W ≤ S.top
  width : W ≤ N
  top : N ≤ 174
  mon : StarSplit.Pass (monoAt T) 1 (W+1)
  clipOK : StarSplit.Pass (StarWeightedClip.row S.u N clip) 1 N
  scan : StarSplit.Pass (row T W S.u clip) 1 W

variable {W N w u m i j k l r t b E cap : ℕ} {T : Raw} {clip : StarWeightedClip.Clip}
  {S : StarLow.Sheet} {K : ℕ → ℕ → ℕ} {α p q β z : ℤ}

def largest (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (f (lo+n)) (largest f lo n)

theorem in_largest {lo n x : ℕ} (f : ℕ → ℕ) (h : lo ≤ x) (h' : x < lo+n) :
    f x ≤ largest f lo n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [largest]
    rcases eq_or_lt_of_le (show x ≤ lo+n by omega) with eq|lt
    · rw [eq]
      exact le_max_left _ _
    exact le_trans (ih lt) (le_max_right _ _)

def rootFee (N : ℕ) (clip : StarWeightedClip.Clip) (S : StarLow.Sheet) (w t : ℕ) :=
  if w < t then 0 else
  if t < N then min (S.pureFee w) (clip (t-1) 0 - StarSplit.offset) else S.pureFee w

def mixed (T : Raw) (u w m i j : ℕ) (K : ℕ → ℕ → ℕ) :=
  largest (fun p =>
    let lo := max (max j m) (p+1)
    largest (fun q => T w m p q - (discount u m (q-p) + 100*K p q)) lo (w+1-lo))
    1 (min i (w+1-m))

def charge (T : Raw) (N : ℕ) (clip : StarWeightedClip.Clip) (S : StarLow.Sheet)
    (w m i t j : ℕ) (K : ℕ → ℕ → ℕ) :=
  max (rootFee N clip S w t) (mixed T S.u w m i j K)

private theorem covers {x y : ℕ} (hx : 1 ≤ x) (hi : x ≤ i) (hy : x < y)
    (hj : j ≤ y) (hm : m ≤ y) (hw : y ≤ w) (hs : x+m ≤ w+1) :
    T w m x y - (discount u m (y-x) + 100*K x y) ≤ mixed T u w m i j K := by
  unfold mixed
  refine le_trans ?_ (in_largest (n := min i (w+1-m)) _ hx (by omega))
  exact in_largest (x := y) (lo := max (max j m) (x+1))
    (n := w+1-max (max j m) (x+1))
    (fun q => T w m x q - (discount u m (q-x) + 100*K x q)) (by omega) (by omega)

private theorem trim (hij : i ≤ j) (hj : j < r) :
    StarWidths.cellsAt j l r ≤ StarWidths.cellsAt i l r := by
  rcases eq_or_lt_of_le hij with he|hlt
  · rw [he]
  have hm := Nat.mul_le_mul_left (l+1) (show r-j+1 ≤ r-i by omega)
  rw [Nat.mul_add,Nat.mul_one] at hm
  unfold StarWidths.cellsAt
  split_ifs <;> omega

theorem root_antitone (hp : 1 ≤ p) (hz : p ≤ z) (hr : z ≤ (r:ℤ)) :
    StarLow.root u w l r z ≤ StarLow.root u w l r p := by
  have a := trim (l := l) (r := r) (i := (p-1).toNat) (j := (z-1).toNat)
    (by omega) (by omega)
  unfold StarLow.root
  exact sub_le_sub (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr a) (Int.natCast_nonneg u)) le_rfl

theorem root_bound (ok : Ready T W N clip S) (hw : w ≤ W) (ht : 1 ≤ t)
    (hr : t ≤ r) (hlr : l+r ≤ w) :
    StarLow.root S.u w l r (t:ℤ) ≤ (rootFee N clip S w t : ℤ) := by
  have pay := ok.base.pureFee w l r (hw.trans ok.size) hlr (by omega)
  have small := root_antitone (u := S.u) (w := w) (l := l) (r := r) (p := 1) (z := (t:ℤ))
    le_rfl (by omega) (by omega)
  unfold rootFee
  rw [ite_eq_right (show ¬ w < t by omega)]
  by_cases cut : t < N
  · rw [ite_eq_left cut]
    obtain ⟨first,price⟩ := StarWeightedClip.checked_cell ok.clipOK ht cut hr
      (hlr.trans (hw.trans ok.width))
    rw [StarWeightedClip.root_eq (hw.trans (ok.width.trans ok.top)) hlr] at price
    have clipped : StarLow.root S.u w l r (t:ℤ) ≤ (↑(clip (t-1) 0 - StarSplit.offset):ℤ) := by
      unfold StarLow.root
      rw [show ((t:ℤ)-1).toNat = t-1 by omega,← Nat.cast_mul]
      omega
    omega
  rw [ite_eq_right cut]
  exact small.trans pay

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

theorem active_eq (ha : 1 ≤ α) (hp : α ≤ p) (hq : p < q)
    (high : q ≤ (↑(174:ℕ):ℤ)) (hb : b ≤ 174) (he : b-q.toNat = (β-q).toNat) :
    StarWindowScan.active α.toNat p.toNat q.toNat b = StarLow.activeCount α p q β := by
  unfold StarWindowScan.active StarLow.activeCount
  rw [fastSame_eq (by omega),fastSame_eq (by omega),fast_eq (by omega) (by omega),
    show α.toNat-1 = (α-1).toNat by omega,show p.toNat-α.toNat = (p-α).toNat by omega,he]

theorem pay (weight : 100 ≤ u) (ha : 1 ≤ α) (hp : α ≤ p) (hq : p < q) (hb : q ≤ β)
    (high : β ≤ (↑(174:ℕ):ℤ))
    (price : u*((p.toNat-α.toNat+1)*(β.toNat-q.toNat+1))+E ≤
      StarSplit.offset + 100*StarWindowScan.active α.toNat p.toNat q.toNat β.toNat + cap) :
    StarLow.visitor u m k α p q β + (E:ℤ) ≤ (StarSplit.offset:ℤ) + cap -
      (discount u m (q.toNat-p.toNat) : ℤ) - 100*(k:ℤ) := by
  have hit := active_eq (β := β) (b := β.toNat) ha hp hq (by omega) (by omega) (by omega)
  rw [hit,show p.toNat-α.toNat = (p-α).toNat by omega,
    show β.toNat-q.toNat = (β-q).toNat by omega] at price
  unfold StarLow.visitor StarWidths.volume
  rw [discount_eq weight (ha.trans hp) hq,← Nat.cast_mul]
  omega

set_option maxHeartbeats 1300000 in
theorem window (ok : Ready T W N clip S) (hw : w ≤ W) (hm : 3 ≤ m)
    (feas : Feasible m w α p q β z) (hq : p < q)
    (hi : p ≤ (i:ℤ)) (hj : (j:ℤ) ≤ q) :
    StarLow.WindowPrice S.u w w m (K p.toNat q.toNat) α p q β z (mixed T S.u w m i j K : ℤ) := by
  obtain ⟨ha,hp,hz,_,hb,high,first,last⟩ := feas
  have lim := hw.trans ok.width
  have top := lim.trans ok.top
  obtain ⟨E,init,earned,price⟩ := bound (a := α.toNat) (p := p.toNat)
    (q := q.toNat) (b := β.toNat) ok.scan (by omega) (by omega) (by omega) (by omega) (by omega)
  have lift := mono (b := β.toNat) (m := m) (p := p.toNat) (q := q.toNat)
    (s := min (q.toNat-α.toNat+1) (β.toNat-p.toNat+1))
    ok.mon (by omega) (by omega) (by omega) (by omega) hw (by omega) (by omega) (by omega)
  have debit := covers (T := T) (u := S.u) (K := K) (x := p.toNat) (y := q.toNat)
    (i := i) (j := j) (m := m) (w := w) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have away := pay (m := m) (k := K p.toNat q.toNat) ok.base.weight ha hp hq hb (by omega) price
  constructor
  · omega
  intro l r _ hlr hr upper
  have earn := earned (max q.toNat r) (by omega) (by omega)
  have hit := active_eq (β := min β (r:ℤ)) (b := max q.toNat r)
    ha hp hq (by omega) (by omega) (by omega)
  rw [hit] at earn
  have root := StarWeightedClip.through ok.top ok.clipOK lim hlr (ha.trans hp) hq
    (by omega) (hz.trans hr)
  have cheaper := root_antitone (l := l) (u := S.u) (w := w) (ha.trans hp) hz hr
  omega

theorem step (ok : Ready T W N clip S) (hw : w ≤ W) (hm : 3 ≤ m) (ht : 1 ≤ t)
    (hj : i = 0 ∨ t < j) :
    StepOK S.u w w w m i t j K (charge T N clip S w m i t j K) := by
  constructor
  · intro l r _ hr _ hlr
    exact le_trans (root_bound ok hw ht hr hlr) (Int.ofNat_le.mpr (le_max_left _ _))
  intro α p q β feas lower upper
  have hq : p < q := by
    have := feas.pos
    have := feas.lower
    have := feas.reach
    omega
  have paid := window (K := K) ok hw hm feas hq lower upper
  have hi : (↑(mixed T S.u w m i j K):ℤ) ≤ (↑(charge T N clip S w m i t j K):ℤ) :=
    Int.ofNat_le.mpr (le_max_right _ _)
  exact ⟨paid.empty.trans hi,fun l r a b c d => (paid.visible l r a b c d).trans hi⟩

end
end Conjectures.Erdos272.Middle.StarGapExtra
