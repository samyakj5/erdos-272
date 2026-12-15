module

public import LeanNext.StarResidual

/-!
paper/tex/pairs.tex, Proposition pairs-pre. For the negative flag at
large minimum size a nonempty blocker list removes at least one step
with width at least twelve. Deduct that step at the box's upper width
and use a common weighted fixed bound for both flags. The positive
flag does not require a blocker and never uses this deduction.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarWeightedRange
open Finset PairAggregate StarLow
open StarBoxes (Region Tree initial Hit skippable directCut)
open StarRangeLow (price budget clip clip_hit tightened)
open StarResidual (removed column Allowance)
open scoped Classical BigOperators
noncomputable section

variable {S : Sheet} {n m g A lo hi first mid stop : ℕ} {B : Finset ℕ}
  {r : Region} {tree : Tree} {ts : List Tree} {Q : Allowance}

def rate (m u : ℕ) : ℕ :=
  if m = 3 then 12*u-1000 else if m = 4 then 6*u-600 else 0

def allowance (u : ℕ) : Allowance := fun _ _ r =>
  if r.ml ≤ 3 then 12*u-1000 else if r.ml = 4 then 6*u-600 else 0

def Funded (S : Sheet) (Q : Allowance) (n : ℕ) : Prop :=
  ∀ m g A B, Domain n m g A B → ∀ r, Hit r n m A → ∀ positive,
    Fixed n m g A S.u B (Q positive g r : ℤ)

theorem funded (fixed : ∀ m g A B, Domain n m g A B →
    Fixed n m g A S.u B (rate m S.u : ℤ)) : Funded S (allowance S.u) n := by
  intro m g A B dom r hit positive c x y z h len hz
  refine (fixed m g A B dom c x y z h len hz).trans (Int.ofNat_le.mpr ?_)
  have hm := hit.2.2.1
  unfold rate allowance
  split_ifs <;> omega

def bonus (positive : Bool) (S : Sheet) (r : Region) : ℕ :=
  if positive then 0 else if 13 ≤ r.ml then S.bare 12 else 0

def pay (S : Sheet) (Q : Allowance) (g : ℕ) (r : Region) : Bool :=
  decide (2 ≤ r.al ∧ 3 ≤ r.ml ∧ r.hi-1 ≤ S.top ∧
    column false S g r + Q false g r < budget S g r + bonus false S r ∧
    column true S g r + Q true g r < budget S g r)

def BareMono (S : Sheet) : Prop :=
  ∀ {a w : ℕ}, a ≤ w → w ≤ S.top → S.bare a ≤ S.bare w

theorem earned (mono : BareMono S) (dom : Domain n m g A B)
    (hit : Hit r n m A) (top : r.hi-1 ≤ S.top)
    (positive : Bool) (needed : positive = false → B.Nonempty) :
    bonus positive S r ≤ ∑ d ∈ removed n B, price positive S g r d := by
  cases positive
  · change (if 13 ≤ r.ml then S.bare 12 else 0) ≤ _
    split
    next tall =>
      obtain ⟨i,hi⟩ := needed rfl
      obtain ⟨pos,bound⟩ := dom.candidates.range i hi
      have hm := hit.2.2.1
      have crossed : i*(m-1) ≤ n-1 :=
        (Nat.le_div_iff_mul_le (by omega : 0 < m-1)).mp bound
      have lower : 12 ≤ (n-1)/i := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr
        rw [mul_comm]
        exact (Nat.mul_le_mul_left i (show 12 ≤ m-1 by omega)).trans crossed
      have wide : 12 ≤ (r.hi-1)/i :=
        lower.trans (Nat.div_le_div_right (Nat.sub_le_sub_right hit.2.1 1))
      have refund : S.bare 12 ≤ price false S g r i :=
        mono wide ((Nat.div_le_self _ _).trans top)
      exact refund.trans (single_le_sum (f := price false S g r)
        (fun _ _ => Nat.zero_le _) (StarResidual.blockers dom hi))
    exact Nat.zero_le _
  exact Nat.zero_le _

def Both (n m g A : ℕ) (B : Finset ℕ) : Prop :=
  ∀ positive : Bool, (positive = false → B.Nonempty) → Coarse positive n m g A B

theorem paid (cert : Certified S) (mono : BareMono S) (fund : Funded S Q n)
    (dom : Domain n m g A B) (hit : Hit r n m A) (ok : pay S Q g r = true) :
    Both n m g A B := by
  intro positive needed
  unfold pay at ok
  obtain ⟨low,high,top,neg,pos⟩ := of_decide_eq_true ok
  have cap : column positive S g r + Q positive g r < budget S g r + bonus positive S r := by
    cases positive
    · exact neg
    exact pos
  have fit := (Nat.sub_le_sub_right hit.2.1 1).trans top
  let bill := ∑ d ∈ live n B, price positive S g r d
  have parts : bonus positive S r + bill ≤ column positive S g r :=
    le_trans (Nat.add_le_add_right (earned mono dom hit top positive needed) _)
      (StarResidual.partition positive hit high)
  have strict : (Q positive g r : ℤ) + (bill:ℤ) < (budget S g r : ℤ) := by
    rw [← Nat.cast_add]
    exact Int.ofNat_lt.mpr (by omega)
  refine ⟨tightened cert,StarRangeLow.tight_cert cert,fit,(Q positive g r : ℤ),
    fund m g A B dom r hit positive,?_⟩
  unfold bill at strict
  rw [Nat.cast_sum] at strict
  refine lt_of_le_of_lt (add_le_add le_rfl (sum_le_sum (fun _ hd =>
    StarRangeLow.price_le positive cert dom hit low high top hd))) ?_
  exact lt_of_lt_of_le strict (StarRangeLow.budget_le cert hit)

def check (S : Sheet) (Q : Allowance) (g : ℕ) : Region → Tree → Bool
  | r, .skip => skippable (clip g r)
  | r, .cut => directCut g (clip g r)
  | r, .pay _ => pay S Q g (clip g r)
  | r, .board mid l h =>
    let s := clip g r
    check S Q g {s with hi := mid} l && check S Q g {s with lo := mid+1} h
  | r, .height mid l h =>
    let s := clip g r
    check S Q g {s with mh := mid} l && check S Q g {s with ml := mid+1} h
  | r, .count mid l h =>
    let s := clip g r
    check S Q g {s with ah := mid} l && check S Q g {s with al := mid+1} h

theorem check_sound (cert : Certified S) (mono : BareMono S) (fund : Funded S Q n)
    (dom : Domain n m g A B) (hit : Hit r n m A)
    (ok : check S Q g r tree = true) : Both n m g A B := by
  induction tree generalizing r with
  | skip => exact (StarRangeLow.cannot_skip dom (clip_hit dom hit) ok).elim
  | cut => exact (StarRangeLow.cannot_cut dom (clip_hit dom hit) ok).elim
  | pay i => exact paid cert mono fund dom (clip_hit dom hit) ok
  | board mid l h il ih =>
    have hc := clip_hit dom hit
    simp only [check,Bool.and_eq_true] at ok
    by_cases hs : n ≤ mid
    · exact il (r := {(clip g r) with hi := mid}) (by simp only [Hit] at hc ⊢; omega) ok.1
    exact ih (r := {(clip g r) with lo := mid+1}) (by simp only [Hit] at hc ⊢; omega) ok.2
  | height mid l h il ih =>
    have hc := clip_hit dom hit
    simp only [check,Bool.and_eq_true] at ok
    by_cases hs : m ≤ mid
    · exact il (r := {(clip g r) with mh := mid}) (by simp only [Hit] at hc ⊢; omega) ok.1
    exact ih (r := {(clip g r) with ml := mid+1}) (by simp only [Hit] at hc ⊢; omega) ok.2
  | count mid l h il ih =>
    have hc := clip_hit dom hit
    simp only [check,Bool.and_eq_true] at ok
    by_cases hs : A ≤ mid
    · exact il (r := {(clip g r) with ah := mid}) (by simp only [Hit] at hc ⊢; omega) ok.1
    exact ih (r := {(clip g r) with al := mid+1}) (by simp only [Hit] at hc ⊢; omega) ok.2

def run (S : Sheet) (Q : Allowance) (lo hi : ℕ) : ℕ → List Tree → Bool
  | _, [] => true
  | first, t::ts => check S Q first (initial lo hi) t && run S Q lo hi (first+1) ts

def BlockOK (S : Sheet) (Q : Allowance) (lo hi first stop : ℕ) : Prop :=
  ∀ g : ℕ, first ≤ g → g < stop → ∃ t, check S Q g (initial lo hi) t = true

theorem run_sound (ok : run S Q lo hi first ts = true) (size : stop ≤ first+ts.length) :
    BlockOK S Q lo hi first stop := by
  induction ts generalizing first with
  | nil =>
    intro g h1 h2
    rw [List.length_nil] at size
    omega
  | cons t ts ih =>
    rw [run,Bool.and_eq_true] at ok
    rw [List.length_cons] at size
    intro g h1 h2
    rcases eq_or_lt_of_le h1 with he|he
    · subst g
      exact ⟨t,ok.1⟩
    exact ih ok.2 (by omega) g he h2

theorem join (left : BlockOK S Q lo hi first mid) (right : BlockOK S Q lo hi mid stop) :
    BlockOK S Q lo hi first stop := by
  intro g hl hu
  rcases lt_or_ge g mid with hm|hm
  · exact left g hl hm
  exact right g hm hu

theorem rows (cert : Certified S) (mono : BareMono S) (fund : Funded S Q n)
    (hl : lo ≤ n) (hh : n ≤ hi) (hu : n ≤ 99) (ok : BlockOK S Q lo hi 2 hi)
    (dom : Domain n m g A B) : Both n m g A B := by
  have hm := dom.short
  have hm' := dom.minimum
  have ha := dom.size
  have hspan := dom.span
  have hga : g ≤ g*(A-1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left g (show 1 ≤ A-1 by omega)
  obtain ⟨t,ht⟩ := ok g dom.step (by omega)
  have hit : Hit (initial lo hi) n m A :=
    ⟨hl,hh,dom.high,show m ≤ 150 by omega,dom.size,show A ≤ 150 by omega⟩
  exact check_sound cert mono fund dom hit ht

theorem table (cert : Certified S) (mono : BareMono S) (fund : Funded S Q n)
    (hl : lo ≤ n) (hh : n ≤ hi) (hu : n ≤ 99) (ok : BlockOK S Q lo hi 2 hi) :
    StarLow.Table n := by
  constructor
  · intro m g A B dom ne
    exact rows cert mono fund hl hh hu ok dom false (fun _ => ne)
  intro m g A B dom _
  exact .inl (rows cert mono fund hl hh hu ok dom true (by simp))

theorem pairCase (cert : Certified S) (mono : BareMono S) (fund : Funded S Q n)
    (hl : lo ≤ n) (hh : n ≤ hi) (hn : 22 ≤ n) (hu : n ≤ 99)
    (ok : BlockOK S Q lo hi 2 hi) : MiddleBridge.PairCase n :=
  StarLow.pairCase hn hu (table cert mono fund hl hh hu ok)

end
end Conjectures.Erdos272.Middle.StarWeightedRange
