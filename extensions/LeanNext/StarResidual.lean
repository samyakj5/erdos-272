module

public import LeanNext.StarRangeLow

/-!
paper/tex/pairs.tex, Proposition pairs-pre, the two flags at lines
657–675. The full-width charge already includes the blocked steps.
Restore their unused prices before comparing the fixed term. An
additional explicit allowance can depend on the flag and region.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarResidual
open Finset ReserveGrid PairAggregate StarLow
open StarBoxes (Region Tree initial Hit skippable directCut)
open StarRangeLow (price total rawBare rawPure budget clip clip_hit tightened)
open scoped Classical BigOperators
noncomputable section

variable {S : Sheet} {n m g A d lo hi first mid stop v : ℕ} {B C : Finset ℕ}
  {r : Region} {tree : Tree} {ts : List Tree} {f : ℕ → ℕ}

abbrev Allowance := Bool → ℕ → Region → ℕ

variable {Q : Allowance} {positive : Bool}

def removed (n : ℕ) (B : Finset ℕ) := (Icc 1 n).filter (Blocked B)

theorem blockers (dom : Domain n m g A B) : B ⊆ removed n B := by
  intro i hi
  obtain ⟨pos,lim⟩ := dom.candidates.range i hi
  have bound : PairBlockers.limit n m ≤ n := (Nat.div_le_self (n-1) (m-1)).trans (by omega)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,lim.trans bound⟩,i,hi,dvd_refl i⟩

def column (positive : Bool) (S : Sheet) (g : ℕ) (r : Region) : ℕ :=
  if positive then rawPure S r.hi + total (StarRangeLow.extra S g r) ((r.hi-1)/r.ml)
  else rawBare S r.hi

theorem full_column (positive : Bool) (hm : 3 ≤ r.ml) :
    (∑ d ∈ Icc 1 r.hi, price positive S g r d) = column positive S g r := by
  cases positive
  · exact (StarRangeLow.total_eq (fun d => S.bare ((r.hi-1)/d)) r.hi).symm
  change (∑ d ∈ Icc 1 r.hi, (S.pureFee ((r.hi-1)/d) + StarRangeLow.extra S g r d)) =
    rawPure S r.hi + total (StarRangeLow.extra S g r) ((r.hi-1)/r.ml)
  rw [sum_add_distrib,StarRangeLow.extra_eq hm,rawPure,StarRangeLow.total_eq]

/-- A step blocked by several members of B is recovered only once. -/
theorem partition (positive : Bool) (hit : Hit r n m A) (hm : 3 ≤ r.ml) :
    (∑ d ∈ removed n B, price positive S g r d) +
      (∑ d ∈ live n B, price positive S g r d) ≤ column positive S g r := by
  rw [removed,live,sum_filter_add_sum_filter_not,← full_column positive hm]
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨low,high⟩ := mem_Icc.mp hi
  exact mem_Icc.mpr ⟨low,high.trans hit.2.1⟩

def Recovered (S : Sheet) (Q : Allowance) (positive : Bool) (r : Region)
    (n m g A : ℕ) (B : Finset ℕ) : Prop :=
  Fixed n m g A S.u B
    ((Q positive g r + ∑ d ∈ removed n B, price positive S g r d : ℕ) : ℤ)

theorem recover (sub : C ⊆ removed n B) (cost : ∀ i ∈ C, f i ≤ price positive S g r i)
    (limit : v ≤ Q positive g r)
    (fixed : Fixed n m g A S.u B ((v + ∑ d ∈ C, f d : ℕ) : ℤ)) :
    Recovered S Q positive r n m g A B := by
  have le : (∑ d ∈ C, f d) ≤ ∑ d ∈ removed n B, price positive S g r d :=
    (sum_le_sum cost).trans (sum_le_sum_of_subset sub)
  intro c x y z grid len hz
  exact (fixed c x y z grid len hz).trans (Int.ofNat_le.mpr (Nat.add_le_add limit le))

theorem recover_blockers (dom : Domain n m g A B)
    (cost : ∀ i ∈ B, f i ≤ price positive S g r i)
    (limit : v ≤ Q positive g r)
    (fixed : Fixed n m g A S.u B ((v + ∑ d ∈ B, f d : ℕ) : ℤ)) :
    Recovered S Q positive r n m g A B :=
  recover (blockers dom) cost limit fixed

theorem recover_flat (fixed : Fixed n m g A S.u B (v : ℤ)) (limit : v ≤ Q positive g r) :
    Recovered S Q positive r n m g A B := by
  intro c x y z grid len hz
  exact (fixed c x y z grid len hz).trans
    (Int.ofNat_le.mpr (limit.trans (Nat.le_add_right ..)))

/-- A lower price shared by the two flags. No monotonicity of mixed
entries is needed. -/
theorem price_floor (positive : Bool) (hit : Hit r n m A)
    (mono : Monotone f) (bare : ∀ w, f w ≤ S.bare w)
    (pure : ∀ w, f w ≤ S.pureFee w) (i : ℕ) :
    f ((n-1)/i) ≤ price positive S g r i := by
  have hw : (n-1)/i ≤ (r.hi-1)/i :=
    Nat.div_le_div_right (Nat.sub_le_sub_right hit.2.1 1)
  refine (mono hw).trans ?_
  cases positive
  · exact bare _
  exact (pure _).trans (Nat.le_add_right ..)

def pay (S : Sheet) (Q : Allowance) (g : ℕ) (r : Region) : Bool :=
  decide (2 ≤ r.al ∧ 3 ≤ r.ml ∧ r.hi-1 ≤ S.top ∧
    column false S g r + Q false g r < budget S g r ∧
    column true S g r + Q true g r < budget S g r)

/-- This is the independent requirement on the fixed costs of an
actual admissible class lying in a paying box. -/
def Funded (S : Sheet) (Q : Allowance) (n : ℕ) : Prop :=
  ∀ m g A B, Domain n m g A B → ∀ r, Hit r n m A → pay S Q g r = true →
    ∀ positive, Recovered S Q positive r n m g A B

theorem paid (cert : Certified S) (fund : Funded S Q n) (dom : Domain n m g A B)
    (hit : Hit r n m A) (ok : pay S Q g r = true) :
    StarRangeLow.Both n m g A B := by
  intro positive
  have fixed := fund _ _ _ _ dom _ hit ok positive
  unfold pay at ok
  obtain ⟨low,high,top,neg,pos⟩ := of_decide_eq_true ok
  have cap : column positive S g r + Q positive g r < budget S g r := by
    cases positive
    · exact neg
    exact pos
  have fit := (Nat.sub_le_sub_right hit.2.1 1).trans top
  let refund := ∑ d ∈ removed n B, price positive S g r d
  let bill := ∑ d ∈ live n B, price positive S g r d
  have parts : refund + bill ≤ column positive S g r := partition positive hit high
  have paid' : Q positive g r + refund + bill < budget S g r := by omega
  have strict : ((Q positive g r + refund : ℕ) : ℤ) + (bill:ℤ) < (budget S g r : ℤ) := by
    rw [← Nat.cast_add]
    exact Int.ofNat_lt.mpr paid'
  refine ⟨tightened cert,StarRangeLow.tight_cert cert,fit,
    ((Q positive g r + refund : ℕ) : ℤ),fixed,?_⟩
  unfold bill at strict
  rw [Nat.cast_sum] at strict
  refine lt_of_le_of_lt (add_le_add le_rfl (sum_le_sum (fun _ hd =>
    StarRangeLow.price_le positive cert dom hit low high top hd))) ?_
  exact lt_of_lt_of_le strict (StarRangeLow.budget_le cert hit)

/-- A zero allowance gives exactly the original endpoint comparison. -/
def zero : Allowance := fun _ _ _ => 0

theorem zero_pay :
    pay S zero g r = true ↔ StarRangeLow.pay S g r = true := by
  simp [pay,StarRangeLow.pay,zero,column,StarRangeLow.bill,max_lt_iff]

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

theorem check_sound (cert : Certified S) (fund : Funded S Q n)
    (dom : Domain n m g A B) (hit : Hit r n m A)
    (ok : check S Q g r tree = true) : StarRangeLow.Both n m g A B := by
  induction tree generalizing r with
  | skip => exact (StarRangeLow.cannot_skip dom (clip_hit dom hit) ok).elim
  | cut => exact (StarRangeLow.cannot_cut dom (clip_hit dom hit) ok).elim
  | pay i => exact paid cert fund dom (clip_hit dom hit) ok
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

theorem rows (cert : Certified S) (fund : Funded S Q n)
    (hl : lo ≤ n) (hh : n ≤ hi) (hu : n ≤ 99) (ok : BlockOK S Q lo hi 2 hi)
    (dom : Domain n m g A B) : StarRangeLow.Both n m g A B := by
  have hm := dom.short
  have hm' := dom.minimum
  have ha := dom.size
  have hspan := dom.span
  have hga : g ≤ g*(A-1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left g (show 1 ≤ A-1 by omega)
  obtain ⟨t,ht⟩ := ok g dom.step (by omega)
  have hit : Hit (initial lo hi) n m A :=
    ⟨hl,hh,dom.high,show m ≤ 150 by omega,dom.size,show A ≤ 150 by omega⟩
  exact check_sound cert fund dom hit ht

theorem table (cert : Certified S) (fund : Funded S Q n)
    (hl : lo ≤ n) (hh : n ≤ hi) (hu : n ≤ 99) (ok : BlockOK S Q lo hi 2 hi) :
    StarLow.Table n := by
  constructor
  · intro m g A B dom _
    exact rows cert fund hl hh hu ok dom false
  intro m g A B dom _
  exact .inl (rows cert fund hl hh hu ok dom true)

theorem pairCase (cert : Certified S) (fund : Funded S Q n)
    (hl : lo ≤ n) (hh : n ≤ hi) (hn : 22 ≤ n) (hu : n ≤ 99)
    (ok : BlockOK S Q lo hi 2 hi) : MiddleBridge.PairCase n :=
  StarLow.pairCase hn hu (table cert fund hl hh hu ok)

end
end Conjectures.Erdos272.Middle.StarResidual
