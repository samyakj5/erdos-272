module

public import LeanNext.StarExtraTree
public import LeanNext.StarExtraCharge
public import LeanNext.StarExactFixed

/-!
paper/tex/pairs.tex, Proposition pairs-pre. At an exact parameter
tuple test every possible blocker list. Deduct the actual blocked
steps and use the signed fixed charge for that list. A positive row
may use the sheet directly, a uniform short-cell bound, or a separate
bound at every possible pivot. Each pivot may also be handed to an
independent closing argument.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarExtraFallback
open StarExtraPivot (listed listed_valid Profile)
open StarExtraCharge (test atPivot unpinned)
open StarGapExtra (Raw Ready)
noncomputable section

abbrev Tail := ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool

def Enough (stop : Tail) (n : ℕ) : Prop :=
  ∀ m g A (L : List ℕ), StarLow.Domain n m g A L.toFinset →
    (∀ u, StarLow.Fixed n m g A u L.toFinset (StarExactFixed.fee n m g A u L)) →
    (∀ P : ℕ, 1 ≤ P → P+m ≤ n → P+g*(A-1) ≤ n-1 →
      Profile n m g A P L.toFinset ∨ stop n m g A P L = true) →
    StarLow.Referral n m g A L.toFinset

def trial (T : Raw) (N : ℕ) (clip : StarWeightedClip.Clip) (S : StarLow.Sheet)
    (stop : Tail) (n m g A : ℕ) (L : List ℕ) (P : ℕ) : Bool :=
  test n m g A S.u (StarExactFixed.fee n m g A S.u L) (listed L)
    (atPivot T N clip S (listed L) n m g A P) || stop n m g A P L

def row (T : Raw) (N : ℕ) (clip : StarWeightedClip.Clip) (S : StarLow.Sheet)
    (stop : Tail) (n m g A : ℕ) (L : List ℕ) : Bool :=
  let pay := test n m g A S.u (StarExactFixed.fee n m g A S.u L) (listed L)
  (decide (L = []) || pay (StarExtraCharge.base S false n m g A)) &&
    (decide (n-2 < g*(A-1)) || (pay (StarExtraCharge.base S true n m g A) ||
      (pay (unpinned T S (listed L) n m g A) ||
        StarSplit.allFrom (trial T N clip S stop n m g A L) 1 (min (n-m) (n-1-g*(A-1))))))

def check (T : Raw) (N : ℕ) (clip : StarWeightedClip.Clip) (S : StarLow.Sheet)
    (stop : Tail) (n m g A : ℕ) : Bool :=
  StarExactFixed.entries n m g (row T N clip S stop n m g A)

variable {W N n m g A : ℕ} {L : List ℕ} {stop : Tail} {T : Raw}
  {S : StarLow.Sheet} {clip : StarWeightedClip.Clip}

theorem row_ok (ready : Ready T W N clip S) (width : n-1 ≤ W) (last : Enough stop n)
    (dom : StarLow.Domain n m g A L.toFinset)
    (fixed : ∀ u, StarLow.Fixed n m g A u L.toFinset (StarExactFixed.fee n m g A u L))
    (ok : row T N clip S stop n m g A L = true) :
    StarExtraTree.Both n m g A L.toFinset := by
  simp only [row,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  have top := width.trans ready.size
  have good := listed_valid L n
  constructor
  · intro ne
    rcases ok.1 with nil|yes
    · subst L
      simp at ne
    exact StarExtraCharge.coarse ready.base top good (fixed S.u) yes
  intro span
  rcases ok.2 with outside|direct|uniform|pivots
  · exact (span.not_gt outside).elim
  · exact .inl (StarExtraCharge.coarse ready.base top good (fixed S.u) direct)
  · right
    apply StarExtraPivot.referral
    intro P hp _ _
    exact StarExtraCharge.unpinned_profile ready width dom good (fixed S.u) hp uniform
  right
  apply last m g A L dom fixed
  intro P hp fit space
  have one := StarSplit.checked pivots le_rfl P hp (by omega)
  rw [trial,Bool.or_eq_true] at one
  exact one.imp_left (StarExtraCharge.pivot_profile ready width dom good (fixed S.u) hp)

theorem covers_with (ready : Ready T W N clip S) (hn : n ≤ 39) (width : n-1 ≤ W)
    (last : Enough stop n) : StarExtraTree.Covers (check T N clip S stop) n := by
  intro m g A B dom ok
  obtain ⟨L,eq,paid,fixed⟩ := StarExactFixed.covered hn dom
    (row T N clip S stop n m g A) ok
  subst B
  exact row_ok ready width last dom fixed paid

def fallback (T : Raw) (N : ℕ) (clip : StarWeightedClip.Clip) (S : StarLow.Sheet) :
    StarExtraTree.Test := check T N clip S (fun _ _ _ _ _ _ => false)

theorem covers (ready : Ready T W N clip S) (hn : n ≤ 39) (width : n-1 ≤ W) :
    StarExtraTree.Covers (fallback T N clip S) n := by
  apply covers_with ready hn width
  intro m g A L _ _ rows
  apply StarExtraPivot.referral
  intro P hp fit space
  exact (rows P hp fit space).resolve_right (by simp)

end
end Conjectures.Erdos272.Middle.StarExtraFallback
