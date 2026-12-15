module

public import LeanNext.StarExtraPivot
public import LeanNext.StarGapExtra

/-!
paper/tex/pairs.tex, Proposition pairs-pre, the positive and negative
comparisons with a fixed blocker list. First apply the ordinary sheet.
For a positive referral, use the actual inner endpoints in the mixed
cap. There is one unconditional cap over all admissible gaps and one
narrower cap at each actual largest start.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarExtraCharge
open Finset PairAggregate StarExtraPivot
open StarGapExtra (Ready Raw largest in_largest)
open scoped Classical BigOperators
noncomputable section

variable {W N u n m g A d P i j w h a b : ℕ} {S : StarLow.Sheet}
  {rule : Rule} {clip : StarWeightedClip.Clip} {T : Raw} {B : Finset ℕ}
  {K : ℕ → ℕ → ℕ} {fee : ℤ} {positive : Bool}

def base (S : StarLow.Sheet) (positive : Bool) (n m g A d : ℕ) : ℕ :=
  if positive then (StarLow.charge S n m g A d).toNat else S.bare ((n-1)/d)

def test (n m g A u : ℕ) (fee : ℤ) (rule : Rule) (f : ℕ → ℕ) : Bool :=
  decide (fee + (bill rule n f : ℤ) < target n m u (StarWidths.credit m g A))

theorem coarse (cert : StarLow.Certified S) (top : n-1 ≤ S.top) (good : Valid rule n B)
    (fixed : StarLow.Fixed n m g A S.u B fee)
    (ok : test n m g A S.u fee rule (base S positive n m g A) = true) :
    StarLow.Coarse positive n m g A B := by
  unfold test at ok
  have strict := of_decide_eq_true ok
  refine ⟨S,cert,top,fee,fixed,?_⟩
  have sum := Int.ofNat_le.mpr (bill_le good (base S positive n m g A))
  rw [Nat.cast_sum] at sum
  refine lt_of_le_of_lt (add_le_add le_rfl (le_trans ?_ sum)) strict
  apply sum_le_sum
  intro d _
  cases positive
  · exact le_rfl
  change StarLow.charge S n m g A d ≤ ((StarLow.charge S n m g A d).toNat : ℤ)
  omega

def atPivot (T : Raw) (N : ℕ) (clip : StarWeightedClip.Clip) (S : StarLow.Sheet)
    (rule : Rule) (n m g A P d : ℕ) : ℕ :=
  let t := StarExtraPivot.first P d
  StarGapExtra.charge T N clip S ((n-1)/d) m (if d ∣ g then P/d else 0) t
    (t+StarWidths.gap g A d) (StarExtraCells.count (rule.clear d) m)

theorem positive_reach (hp : 1 ≤ P) (hd : 0 < d) : 1 ≤ StarExtraPivot.first P d := by
  unfold StarExtraPivot.first
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [one_mul]
  omega

theorem good_gap (hg : 2 ≤ g) (ha : 2 ≤ A) (hd : 0 < d) (dv : d ∣ g) :
    1 ≤ StarWidths.gap g A d := by
  have atLeast : 1 ≤ g/d := (Nat.le_div_iff_mul_le hd).mpr
    (by rw [one_mul]; exact Nat.le_of_dvd (by omega) dv)
  exact Nat.mul_pos atLeast (show 0 < A-1 by omega)

theorem alternatives (hg : 2 ≤ g) (ha : 2 ≤ A) (hd : 0 < d) :
    (if d ∣ g then P/d else 0) = 0 ∨
    StarExtraPivot.first P d < StarExtraPivot.first P d + StarWidths.gap g A d := by
  by_cases dv : d ∣ g
  · right
    have := good_gap hg ha hd dv
    omega
  left
  exact ite_eq_right dv

theorem pivot_line (ready : Ready T W N clip S) (width : n-1 ≤ W)
    (dom : StarLow.Domain n m g A B) (hp : 1 ≤ P) (hd : d ∈ live n B) :
    line rule n m g A P d S.u (atPivot T N clip S rule n m g A P d) := by
  have pos := (mem_Icc.mp (mem_filter.mp hd).1).1
  exact StarGapExtra.step (K := StarExtraCells.count (rule.clear d) m)
    ready ((Nat.div_le_self _ d).trans width) dom.high (positive_reach hp pos)
    (alternatives dom.step dom.size pos)

theorem pivot_profile (ready : Ready T W N clip S) (width : n-1 ≤ W)
    (dom : StarLow.Domain n m g A B) (good : Valid rule n B)
    (fixed : StarLow.Fixed n m g A S.u B fee) (hp : 1 ≤ P)
    (ok : test n m g A S.u fee rule (atPivot T N clip S rule n m g A P) = true) :
    Profile n m g A P B := by
  unfold test at ok
  have strict := of_decide_eq_true ok
  exact ⟨rule,S.u,fee,atPivot T N clip S rule n m g A P,ready.base.weight,good,
    fixed,fun _ hd => pivot_line ready width dom hp hd,strict⟩

/-- An upper bound for all p,q with q-p at least h, independent of P. -/
def broad (T : Raw) (u w m h : ℕ) (K : ℕ → ℕ → ℕ) : ℕ :=
  largest (fun p =>
    let lo := max (p+h) m
    largest (fun q => T w m p q - (StarWeightedShort.discount u m (q-p) + 100*K p q))
      lo (w+1-lo)) 1 (w+1-m)

def unpinned (T : Raw) (S : StarLow.Sheet) (rule : Rule) (n m g A d : ℕ) :=
  let w := (n-1)/d
  max (S.pureFee w) (if d ∣ g then
    broad T S.u w m (StarWidths.gap g A d) (StarExtraCells.count (rule.clear d) m) else 0)

theorem largest_le {f : ℕ → ℕ} {lo len cap : ℕ}
    (bound : ∀ i, lo ≤ i → i < lo+len → f i ≤ cap) : largest f lo len ≤ cap := by
  induction len with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [largest]
    exact max_le (bound _ (by omega) (by omega)) (ih (fun i hi hu => bound i hi (by omega)))

theorem mixed_le (sep : i+h ≤ j) :
    StarGapExtra.mixed T u w m i j K ≤ broad T u w m h K := by
  unfold StarGapExtra.mixed
  refine largest_le fun p hp pu => ?_
  refine largest_le fun q hq qu => ?_
  unfold broad
  refine le_trans ?_ (in_largest (n := w+1-m) _ hp (by omega))
  exact in_largest (x := q) (lo := max (p+h) m) (n := w+1-max (p+h) m)
    (fun y => T w m p y - (StarWeightedShort.discount u m (y-p) + 100*K p y))
    (by omega) (by omega)

theorem unpinned_bound (hd : 0 < d) :
    atPivot T N clip S rule n m g A P d ≤ unpinned T S rule n m g A d := by
  have hi : P/d ≤ StarExtraPivot.first P d :=
    Nat.div_le_div_right (show P ≤ P+d-1 by omega)
  unfold atPivot StarGapExtra.charge unpinned
  apply max_le_max
  · unfold StarGapExtra.rootFee
    split_ifs <;> omega
  by_cases dv : d ∣ g
  · simp only [ite_eq_left dv]
    exact mixed_le (by omega)
  simp only [ite_eq_right dv,StarGapExtra.mixed,Nat.zero_min,largest,le_refl]

theorem unpinned_profile (ready : Ready T W N clip S) (width : n-1 ≤ W)
    (dom : StarLow.Domain n m g A B) (good : Valid rule n B)
    (fixed : StarLow.Fixed n m g A S.u B fee) (hp : 1 ≤ P)
    (ok : test n m g A S.u fee rule (unpinned T S rule n m g A) = true) :
    Profile n m g A P B := by
  unfold test at ok
  have strict := of_decide_eq_true ok
  refine ⟨rule,S.u,fee,unpinned T S rule n m g A,ready.base.weight,good,
    fixed,?_,strict⟩
  intro d hd
  have pos := (mem_Icc.mp (mem_filter.mp hd).1).1
  have bound : (atPivot T N clip S rule n m g A P d : ℤ) ≤
      (unpinned T S rule n m g A d : ℤ) := Int.ofNat_le.mpr (unpinned_bound pos)
  have step := pivot_line (rule := rule) ready width dom hp hd
  constructor
  · intro l r hl ht hr hw
    exact (step.roots l r hl ht hr hw).trans bound
  intro α p q β feas left right
  have win := step.windows α p q β feas left right
  exact ⟨win.empty.trans bound,fun l r a b c d => (win.visible l r a b c d).trans bound⟩

end
end Conjectures.Erdos272.Middle.StarExtraCharge
