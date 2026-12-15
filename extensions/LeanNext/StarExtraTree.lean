module

public import LeanNext.StarWeightedRange

/-!
paper/tex/pairs.tex, Proposition pairs-pre. Keep the common weighted
price on every box where it succeeds. An alternative leaf can hand
one exact (n,m,g,A) to a stronger checker. It must cover every
admissible blocker list for that class. No exceptional index is
assumed absent.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarExtraTree
open Finset StarLow
open StarBoxes (Region Tree initial Hit skippable directCut)
open StarRangeLow (clip clip_hit)
open StarResidual (Allowance)
open StarWeightedRange (Funded BareMono)
noncomputable section

abbrev Test := ℕ → ℕ → ℕ → ℕ → Bool

def Both (n m g A : ℕ) (B : Finset ℕ) : Prop :=
  (B.Nonempty → Coarse false n m g A B) ∧
    (g*(A-1) ≤ n-2 → Coarse true n m g A B ∨ Referral n m g A B)

def Covers (F : Test) (n : ℕ) : Prop :=
  ∀ m g A B, Domain n m g A B → F n m g A = true → Both n m g A B

def accept (S : Sheet) (Q : Allowance) (F : Test) (g : ℕ) (r : Region) (id : ℕ) : Bool :=
  if id = 0 then StarWeightedRange.pay S Q g r else
    decide (r.lo = r.hi ∧ r.ml = r.mh ∧ r.al = r.ah) && F r.lo r.ml g r.al

variable {S : Sheet} {n m g A lo hi first mid stop id : ℕ} {B : Finset ℕ}
  {r : Region} {tree : Tree} {ts : List Tree} {Q : Allowance} {F : Test}

theorem accepted (cert : Certified S) (mono : BareMono S) (fund : Funded S Q n)
    (covers : Covers F n) (dom : Domain n m g A B) (hit : Hit r n m A)
    (ok : accept S Q F g r id = true) : Both n m g A B := by
  unfold accept at ok
  split at ok
  · have base := StarWeightedRange.paid cert mono fund dom hit ok
    exact ⟨fun ne => base false (fun _ => ne),fun _ => .inl (base true (by simp))⟩
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hn,hm,ha⟩,check⟩ := ok
  unfold Hit at hit
  rw [show r.lo = n by omega,show r.ml = m by omega,show r.al = A by omega] at check
  exact covers m g A B dom check

def check (S : Sheet) (Q : Allowance) (F : Test) (g : ℕ) : Region → Tree → Bool
  | r, .skip => skippable (clip g r)
  | r, .cut => directCut g (clip g r)
  | r, .pay id => accept S Q F g (clip g r) id
  | r, .board mid l h =>
    let s := clip g r
    check S Q F g {s with hi := mid} l && check S Q F g {s with lo := mid+1} h
  | r, .height mid l h =>
    let s := clip g r
    check S Q F g {s with mh := mid} l && check S Q F g {s with ml := mid+1} h
  | r, .count mid l h =>
    let s := clip g r
    check S Q F g {s with ah := mid} l && check S Q F g {s with al := mid+1} h

theorem check_sound (cert : Certified S) (mono : BareMono S) (fund : Funded S Q n)
    (covers : Covers F n)
    (dom : Domain n m g A B) (hit : Hit r n m A)
    (ok : check S Q F g r tree = true) : Both n m g A B := by
  induction tree generalizing r with
  | skip => exact (StarRangeLow.cannot_skip dom (clip_hit dom hit) ok).elim
  | cut => exact (StarRangeLow.cannot_cut dom (clip_hit dom hit) ok).elim
  | pay i => exact accepted cert mono fund covers dom (clip_hit dom hit) ok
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

def run (S : Sheet) (Q : Allowance) (F : Test) (lo hi : ℕ) : ℕ → List Tree → Bool
  | _, [] => true
  | first, t::ts => check S Q F first (initial lo hi) t && run S Q F lo hi (first+1) ts

def BlockOK (S : Sheet) (Q : Allowance) (F : Test) (lo hi first stop : ℕ) : Prop :=
  ∀ g : ℕ, first ≤ g → g < stop → ∃ t, check S Q F g (initial lo hi) t = true

theorem run_sound (ok : run S Q F lo hi first ts = true) (size : stop ≤ first+ts.length) :
    BlockOK S Q F lo hi first stop := by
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

theorem join (left : BlockOK S Q F lo hi first mid) (right : BlockOK S Q F lo hi mid stop) :
    BlockOK S Q F lo hi first stop := by
  intro g hl hu
  rcases lt_or_ge g mid with hm|hm
  · exact left g hl hm
  exact right g hm hu

theorem rows (cert : Certified S) (mono : BareMono S) (fund : Funded S Q n)
    (covers : Covers F n)
    (hl : lo ≤ n) (hh : n ≤ hi) (hu : n ≤ 99) (ok : BlockOK S Q F lo hi 2 hi)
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
  exact check_sound cert mono fund covers dom hit ht

theorem table (cert : Certified S) (mono : BareMono S) (fund : Funded S Q n)
    (covers : Covers F n)
    (hl : lo ≤ n) (hh : n ≤ hi) (hu : n ≤ 99) (ok : BlockOK S Q F lo hi 2 hi) :
    StarLow.Table n := by
  constructor
  · intro m g A B dom ne
    exact (rows cert mono fund covers hl hh hu ok dom).1 ne
  intro m g A B dom span
  exact (rows cert mono fund covers hl hh hu ok dom).2 span

theorem pairCase (cert : Certified S) (mono : BareMono S) (fund : Funded S Q n)
    (covers : Covers F n)
    (hl : lo ≤ n) (hh : n ≤ hi) (hn : 22 ≤ n) (hu : n ≤ 99)
    (ok : BlockOK S Q F lo hi 2 hi) : MiddleBridge.PairCase n :=
  StarLow.pairCase hn hu (table cert mono fund covers hl hh hu ok)

end
end Conjectures.Erdos272.Middle.StarExtraTree
