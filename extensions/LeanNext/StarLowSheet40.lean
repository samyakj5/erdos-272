module

public import LeanNext.StarLowSheet
public import LeanNext.StarEntries40

/-!
A second support table can replace the mixed charge for widths up to
its own limit. The bare and pure charges continue to use the original
certificate on the entire range. The comparison is local in width,
so there is no ordering assumption between the two mixed tables.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarLowSheet40
open Finset ReserveGrid PairWindow
noncomputable section

variable {N w m l r i j : ℕ} {α p q β cap : ℤ} {loss : StarWidths.Loss}
  {S : StarBoxes.Sheet} {T : StarIntervalTable.Table} {H : StarSplit.Hull}
  {rows : ℕ → ℕ} {B : StarLow.Sheet}

open StarInterval in
private theorem side (hl : l ≤ 574) : Plane.atCell l l / 2 = same 0 l := by
  rw [Plane.verified Plane.checked hl hl, same, rectangle_eq]
  simp only [Plane.pref, ordered, stripe, Nat.zero_add]

private theorem root_eq (high : N ≤ 574) (ok : StarIntervalTable.RootReady N rows)
    (hw : w ≤ N) (hlr : l+r ≤ w) :
    StarIntervalTable.packedRoot rows l r = StarInterval.rootPrice w l r := by
  have hl : l ≤ 574 := by omega
  have hr : r ≤ 574 := by omega
  rw [StarInterval.rootPrice,ite_eq_left hlr]
  change _ = StarInterval.same 0 l + StarInterval.same 0 r + Plane.pref l r
  rw [StarIntervalTable.packedRoot_eq ok l r (hlr.trans hw),
    StarIntervalTable.root,side hl,side hr,Plane.verified Plane.checked hl hr]

private theorem trim (hij : i ≤ j) (hj : j < r) :
    StarWidths.cellsAt j l r ≤ StarWidths.cellsAt i l r := by
  rcases eq_or_lt_of_le hij with he|hlt
  · rw [he]
  have hm := Nat.mul_le_mul_left (l+1) (show r-j+1 ≤ r-i by omega)
  rw [Nat.mul_add,Nat.mul_one] at hm
  unfold StarWidths.cellsAt
  split_ifs <;> omega

private theorem less_root (price : loss.root l r = StarInterval.rootPrice w l r)
    (ha : 1 ≤ α) (hp : α ≤ p) (hr : p ≤ (r:ℤ)) :
    StarLow.root 105 w l r p ≤ StarWidths.base loss 105 (p-α).toNat l r := by
  unfold StarLow.root StarWidths.base
  rw [price]
  have ht := trim (i := (p-α).toNat) (j := (p-1).toNat) (l := l) (r := r)
    (by omega) (by omega)
  exact sub_le_sub (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ht) (Int.natCast_nonneg _)) le_rfl

private theorem visitor_le :
    StarLow.visitor 105 m 0 α p q β ≤
      StarWidths.volume 105 (p-α).toNat (β-q).toNat -
        100 * (StarLow.activeCount α p q β : ℤ) := by
  unfold StarLow.visitor
  have h := mul_nonneg (show (0:ℤ) ≤ (↑(105:ℕ):ℤ)-100 by omega)
    (Int.natCast_nonneg (StarLow.shorts m p q))
  omega

set_option maxHeartbeats 800000 in
private theorem window (hw : w ≤ N) (safe : StarWidths.Safe N loss)
    (roots : ∀ l r, l+r ≤ w → loss.root l r = StarInterval.rootPrice w l r)
    (ha : 1 ≤ α) (hp : α ≤ p) (hq : p < q) (hb : q ≤ β) (high : β ≤ (w:ℤ))
    (bound : StarWidths.Price loss N 105 (p-α).toNat (β-q).toNat cap) :
    StarLow.WindowPrice 105 w w m 0 α p q β p cap := by
  have top : β ≤ (N:ℤ) := by omega
  have count : primitiveCount (active α p q β) = StarLow.activeCount α p q β :=
    StarInterval.active_exact ha hp hq.le hb
  have away := visitor_le (m := m) (α := α) (p := p) (q := q) (β := β)
  constructor
  · have h := safe.whole α p q β ha hp hq.le hb top
    rw [count] at h
    have := bound.empty
    omega
  intro l r _ hlr hr _
  have visible := bound.visible ((r:ℤ)-q).toNat (by omega) l r (by omega)
    (by omega) (by omega)
  have refund := safe.clipped α p q β r ha hp hq.le hb top hr
  have clipped : primitiveCount (active α p q β ∩ Icc 1 (r:ℤ)) =
      StarLow.activeCount α p q (min β (r:ℤ)) :=
    StarInterval.clipped_exact ha hp hq.le hb hr
  rw [show (β-max q (r:ℤ)).toNat = (β-q).toNat - ((r:ℤ)-q).toNat by omega,
    count,clipped] at refund
  have pay := less_root (roots l r hlr) ha hp hr
  omega

def lookup (S : StarBoxes.Sheet) (w m h : ℕ) : ℕ :=
  if h+1 ≤ w ∧ m ≤ w then S.cap (w-1-h) (w-m) else 0

def splice (S : StarBoxes.Sheet) (B : StarLow.Sheet) : StarLow.Sheet :=
  { B with mixed := fun w m h => if w ≤ S.top then lookup S w m h else B.mixed w m h }

theorem splice_certified (base : StarLow.Certified B) (hu : B.u = 105)
    (table : StarIntervalTable.Ready S.top T)
    (primitives : StarIntervalTable.RootReady S.top rows)
    (roots : StarSplit.Pass (StarSplit.checkRoot (StarSheet.source T rows) H S.top) 1 (S.top+1))
    (clips : StarSplit.Pass (StarSplit.checkClip H S.top) 0 (S.top-1))
    (widths : StarSplit.Pass (StarSplit.checkWidth (StarSheet.source T rows) H S) 0 (S.top-1))
    (mono : StarSplit.Pass (StarSplit.checkMono S) 0 (S.top-1)) :
    StarLow.Certified (splice S B) := by
  refine ⟨base.weight,base.bare,base.pureFee,?_⟩
  intro w m h hw hm hh α p q β feas sep
  change StarLow.WindowPrice B.u w w m 0 α p q β p
    (↑(if w ≤ S.top then lookup S w m h else B.mixed w m h) : ℤ)
  by_cases cut : w ≤ S.top
  · obtain ⟨ha,hp,_,_,hb,high,first,last⟩ := feas
    have fit : h+1 ≤ w ∧ m ≤ w := by omega
    rw [ite_eq_left cut,hu,lookup,ite_eq_left fit]
    have prices : StarBoxes.Bounds S (StarSplit.dataLoss (StarSheet.source T rows)) := by
      refine StarBoxes.prefix_bounds ?_ ?_
      · intro a b s t
        exact StarSplit.prefix_le mono
      intro a b
      exact StarSplit.price roots clips widths
    apply window cut (StarSheet.safe table primitives)
      (fun _ _ hx => root_eq table.bound primitives cut hx) ha hp (by omega) hb high
    exact prices (w-1-h) (w-m) _ _ (by omega) (by omega) (by omega) (by omega)
  rw [ite_eq_right cut]
  exact base.mixed w m h hw hm hh α p q β feas sep

def weights := StarLowSheet.weights

def sheet (u : ℕ) : StarLow.Sheet := splice StarEntries40.sheet (StarLowSheet.sheet u)

open StarEntries40 in
private theorem small : StarIntervalTable.Ready StarEntries40.N StarEntries40.table :=
  ⟨by decide +kernel, fun t ht => Cert.allIntervals t (Nat.zero_le t) (Nat.lt_succ_of_le ht)⟩

open StarEntries40 in
private theorem rootReady : StarIntervalTable.RootReady StarEntries40.N StarEntries40.roots :=
  fun r hr => Cert.allPrimitive r (Nat.zero_le r) (Nat.lt_succ_of_le hr)

theorem certified {u : ℕ} (hu : weights.contains u = true) : StarLow.Certified (sheet u) := by
  have eq : u = 105 := by simpa [weights,StarLowSheet.weights] using hu
  exact splice_certified (S := StarEntries40.sheet) (H := StarEntries40.hull)
    (StarLowSheet.certified hu) eq small rootReady
    StarEntries40.Cert.allSupporting StarEntries40.Cert.allClips
    StarEntries40.Cert.allWidths StarEntries40.Cert.allMonotone

end
end Conjectures.Erdos272.Middle.StarLowSheet40
