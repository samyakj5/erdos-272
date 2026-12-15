module

public import LeanNext.StarGapExtra

/-!
Direct pricing on the remaining pivot records. Keep the true reach
t in every through term and retain the separate limits L and R.
The scan starts at q to include earlier through extents, including
when the first admissible right endpoint is strictly later than q.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarGapExtra
open PairWindow
open StarWeightedShort (discount)
noncomputable section

variable {u w L R m i t j l r k a p q b s E : ℕ} {K : ℕ → ℕ → ℕ}

def exactRoot (u w L t r : ℕ) : ℕ :=
  largest (fun l => StarSplit.offset + u*StarWidths.cellsAt (t-1) l r -
    100*StarIntervalTable.packedRoot StarEntries.roots l r) 0 (min L (w-r)+1)

def prefixRoot (u w L t q : ℕ) : ℕ :=
  largest (exactRoot u w L t) t (q+1-t)

def throughAt (u w L t q b : ℕ) : ℕ :=
  if b = q then prefixRoot u w L t q else exactRoot u w L t b

def refund (a p q b : ℕ) : ℕ := 100*StarWindowScan.active a p q b

def earned (u w L t a p q b : ℕ) := throughAt u w L t q b + refund a p q b

def sweep (u w L t m a p q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | len+1, b, E =>
    let peak := max E (earned u w L t a p q b)
    let pay := if p+m ≤ b+1 then
      u*((p-a+1)*(b-q+1)) + peak - (StarSplit.offset + refund a p q b) else 0
    max pay (sweep u w L t m a p q len (b+1) peak)

def exactPair (u w L R t m p q : ℕ) :=
  largest (fun a => sweep u w L t m a p q (R+1-q) q StarSplit.offset) 1 (min p (q+1-m))

def exactRight (u w L R m t j : ℕ) (K : ℕ → ℕ → ℕ) (p : ℕ) :=
  largest (fun q =>
    exactPair u w L R t m p q - (discount u m (q-p) + 100*K p q))
    (max j m) (R+1-max j m)

def trueFee (u w L R m i t j : ℕ) (K : ℕ → ℕ → ℕ) :=
  max (prefixRoot u w L t R - StarSplit.offset)
    (largest (exactRight u w L R m t j K) 1 (min i (R+1-m)))

private theorem exactRoot_ge (hw : w ≤ 174) (hl : l ≤ L) (hlr : l+r ≤ w) :
    StarLow.root u w l r (t:ℤ) + (StarSplit.offset:ℤ) ≤ (exactRoot u w L t r : ℤ) := by
  have one := in_largest (n := min L (w-r)+1) (x := l) (lo := 0)
    (fun x => StarSplit.offset + u*StarWidths.cellsAt (t-1) x r -
      100*StarIntervalTable.packedRoot StarEntries.roots x r)
    (Nat.zero_le _) (by omega)
  change StarSplit.offset + u*StarWidths.cellsAt (t-1) l r -
      100*StarIntervalTable.packedRoot StarEntries.roots l r ≤ exactRoot u w L t r at one
  rw [StarWeightedClip.root_eq hw hlr] at one
  unfold StarLow.root
  rw [show ((t:ℤ)-1).toNat = t-1 by omega,← Nat.cast_mul]
  omega

private theorem prefix_ge (ht : t ≤ r) (hr : r ≤ q) :
    exactRoot u w L t r ≤ prefixRoot u w L t q :=
  in_largest (n := q+1-t) (exactRoot u w L t) ht (by omega)

private theorem through_ge (hw : w ≤ 174) (hl : l ≤ L) (hlr : l+r ≤ w) (hr : t ≤ r) :
    StarLow.root u w l r (t:ℤ) + (StarSplit.offset:ℤ) ≤
      (throughAt u w L t q (max q r) : ℤ) := by
  refine le_trans (exactRoot_ge hw hl hlr) (Int.ofNat_le.mpr ?_)
  unfold throughAt
  split
  · exact prefix_ge hr (by omega)
  next ne => rw [show max q r = r by omega]

private theorem sweep_ge {len start : ℕ} (low : start ≤ b) (high : b < start+len)
    (fit : p+m ≤ b+1) :
    ∃ F : ℕ, E ≤ F ∧ (∀ j, start ≤ j → j ≤ b → earned u w L t a p q j ≤ F) ∧
      u*((p-a+1)*(b-q+1)) + F ≤ StarSplit.offset + refund a p q b +
        sweep u w L t m a p q len start E := by
  induction len generalizing start E with
  | zero => omega
  | succ n ih =>
    let peak := max E (earned u w L t a p q start)
    have previous : E ≤ peak := le_max_left _ _
    have current : earned u w L t a p q start ≤ peak := le_max_right _ _
    rcases eq_or_lt_of_le low with eq|lt
    · subst b
      refine ⟨peak,previous,?_,?_⟩
      · intro j h1 h2
        rw [show j = start by omega]
        exact current
      rw [sweep,ite_eq_left fit]
      unfold peak
      omega
    obtain ⟨F,hF,seen,last⟩ := ih (start := start+1) (E := peak) (by omega) (by omega)
    refine ⟨F,previous.trans hF,?_,?_⟩
    · intro j h1 h2
      rcases eq_or_lt_of_le h1 with eq|lt'
      · subst j
        exact current.trans hF
      exact seen j lt' h2
    rw [sweep]
    exact last.trans (add_le_add le_rfl (le_max_right _ _))

private theorem pair_ge (ha : 1 ≤ a) (hp : a ≤ p) (first : a+m ≤ q+1) :
    sweep u w L t m a p q (R+1-q) q StarSplit.offset ≤ exactPair u w L R t m p q :=
  in_largest (n := min p (q+1-m))
    (fun x => sweep u w L t m x p q (R+1-q) q StarSplit.offset) ha (by omega)

private theorem trueFee_ge (hp : 1 ≤ p) (hi : p ≤ i) (last : p+m ≤ R+1)
    (hj : j ≤ q) (hm : m ≤ q) (hq : q ≤ R) :
    exactPair u w L R t m p q - (discount u m (q-p) + 100*K p q) ≤
      trueFee u w L R m i t j K := by
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (in_largest (n := min i (R+1-m))
    (exactRight u w L R m t j K) hp (by omega))
  exact in_largest (x := q) (lo := max j m) (n := R+1-max j m)
    (fun x => exactPair u w L R t m p x - (discount u m (x-p) + 100*K p x))
    (by omega) (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem true_step (hu : 100 ≤ u) (hw : w ≤ 174) (_hL : L ≤ w) (hR : R ≤ w)
    (_hm : 3 ≤ m) (_ht : 1 ≤ t) (hj : i = 0 ∨ t < j) :
    StepOK u w L R m i t j K (trueFee u w L R m i t j K) := by
  constructor
  · intro l r hl ht hr hlr
    have h := exactRoot_ge (u := u) (t := t) hw hl hlr
    have h' := prefix_ge (u := u) (w := w) (L := L) ht hr
    have bounded : StarLow.root u w l r (t:ℤ) ≤
        (↑(prefixRoot u w L t R - StarSplit.offset):ℤ) := by omega
    exact bounded.trans (Int.ofNat_le.mpr (le_max_left _ _))
  intro α x y β feas lower upper
  obtain ⟨ha,hx,hreach,_,hy,high,first,last⟩ := feas
  have hq : x < y := by omega
  obtain ⟨F,init,seen,price⟩ := sweep_ge (u := u) (w := w) (L := L) (t := t) (m := m)
    (a := α.toNat) (p := x.toNat) (q := y.toNat) (b := β.toNat)
    (len := R+1-y.toNat) (start := y.toNat) (E := StarSplit.offset)
    (by omega) (by omega) (by omega)
  have lift := pair_ge (u := u) (w := w) (L := L) (R := R) (t := t) (m := m)
    (a := α.toNat) (p := x.toNat) (q := y.toNat) (by omega) (by omega) (by omega)
  have cap := trueFee_ge (u := u) (w := w) (L := L) (R := R) (t := t) (m := m)
    (K := K) (i := i) (j := j) (p := x.toNat) (q := y.toNat)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold refund at price
  have away := pay (m := m) (k := K x.toNat y.toNat) hu ha hx hq hy (by omega) price
  constructor
  · omega
  intro l r hl hlr hr upper'
  have earn := seen (max y.toNat r) (by omega) (by omega)
  have hit := active_eq (β := min β (r:ℤ)) (b := max y.toNat r)
    ha hx hq (by omega) (by omega) (by omega)
  unfold earned refund at earn
  rw [hit] at earn
  have through := through_ge (u := u) (t := t) (q := y.toNat) hw hl hlr (by omega)
  omega

end
end Conjectures.Erdos272.Middle.StarGapExtra
