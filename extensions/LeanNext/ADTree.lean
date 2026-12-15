module

public import LeanNext.ADDepthCount
public import LeanNext.ADDepthCharge

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-budget.
A partial mask that does not yet pay for the family may be refined by
one further step. Both children are required. Test geometric feasibility,
then the weighted graph bound, then the direct short-progression count.
The remaining cases are explicit leaves to be discharged separately. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADTree
open Finset WorstPoint ReserveGrid PairAggregate StarNegative CoverGraph
open ADDepth (Valid flagged)
open ADFront (mixed mem_mixed)
open ADDepthCharge (Can)
open StarIntervalTable (scan scan_sound)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n i g k M fuel : ℕ} {c u : ℤ}

def bump (g k : ℕ) := k-1+2^(g-1)+1

private theorem prior (lo : 2 ≤ i) (hi : i ≤ g) :
    flagged (bump g k) i ↔ flagged k i := by
  have factor : (2:ℕ)^(g-1) = (2^(g-i)*2)*2^(i-2) := by
    rw [← pow_succ,← pow_add,show g-i+1+(i-2) = g-1 by omega]
  have pos : 0 < (2:ℕ)^(i-2) := Nat.pow_pos (by decide)
  unfold flagged bump
  rw [Nat.add_sub_cancel,factor,Nat.add_mul_div_right _ _ pos]
  by_cases zero : k = 0
  · subst k
    simp only [Nat.zero_sub,Nat.zero_div]
    omega
  omega

private theorem change_last (lo : 1 ≤ g) (bound : k < 2^(g-1)+1) :
    ¬ flagged k (g+1) ∧ flagged (bump g k) (g+1) ∧
    bump g k < 2^(g+1-1)+1 ∧ k < 2^(g+1-1)+1 := by
  have pos : 0 < (2:ℕ)^(g-1) := Nat.pow_pos (by decide)
  have zero : (k-1) / 2^(g-1) = 0 := Nat.div_eq_of_lt (by omega)
  have power : (2:ℕ)^(g+1-1) = 2^(g-1)*2 := by
    rw [← pow_succ,show g-1+1=g+1-1 by omega]
  have div : (k-1+2^(g-1)) / 2^(g-1) = 1 := by
    have := Nat.add_mul_div_right (k-1) 1 pos
    simpa only [one_mul,zero,zero_add] using this
  unfold flagged bump
  rw [show g+1-2 = g-1 by omega,
    show k-1+2^(g-1)+1-1 = k-1+2^(g-1) by omega,div,zero,power]
  omega

theorem advance (lo : 1 ≤ g) (bound : k < 2^(g-1)+1) (v : Valid F c g k) :
    (k < 2^(g+1-1)+1 ∧ Valid F c (g+1) k) ∨
    (bump g k < 2^(g+1-1)+1 ∧ Valid F c (g+1) (bump g k)) := by
  obtain ⟨absent,present,up,stay⟩ := change_last lo bound
  have before (i : ℕ) (hi : i ≤ g) : i ∈ mixed F c (g+1) ↔ i ∈ mixed F c g := by
    simp only [mem_mixed,hi,show i ≤ g+1 by omega,true_and]
  by_cases last : g+1 ∈ mixed F c (g+1)
  · refine .inr ⟨up,⟨fun _ => ⟨_,last⟩,fun _ => present.1⟩,?_⟩
    intro i low top
    by_cases eq : i = g+1
    · subst i
      exact iff_of_true present last
    have prev : i ≤ g := by omega
    rw [prior low prev,before i prev]
    exact v.2 i low prev
  refine .inl ⟨stay,?_,?_⟩
  · rw [v.1]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(before i (mem_mixed.mp hi).2.1).mpr hi⟩
    rintro ⟨i,hi⟩
    have hne : i ≠ g+1 := by rintro rfl; exact last hi
    have hi' := (mem_mixed.mp hi).2.1
    exact ⟨i,(before i (by omega)).mp hi⟩
  intro i low top
  by_cases eq : i = g+1
  · subst i
    exact iff_of_false absent last
  rw [before i (by omega)]
  exact v.2 i low (by omega)

def possible (g k n h : ℕ) :=
  scan (fun j => decide (flagged k (j+2) → h*(j+2) ≤ n-1)) (g-1)

theorem feasible (w : Witness F n c W) (hr : Right F c) (v : Valid F c g k) :
    possible g k n W.card = true := by
  have check : ∀ j < g-1, flagged k (j+2) → W.card*(j+2) ≤ n-1 := by
    intro j hj flag
    have occ := ADDepth.occupied v (by omega : j+2 ≤ g) flag
    obtain ⟨α,p,q,β,l,r,_,_,win,_⟩ :=
      PairWindow.aligned_window w.good w.inside w.point (by omega : 0 < j+2) occ.1 hr
        (card_pos.mp occ.2) w.lower (by decide : 100 ≤ 115) ∅
    have room := StarWidths.room w.point (j+2)
    have low := win.pos
    have high := win.upper
    have last := win.bound
    have first := win.firstSize
    exact (Nat.le_div_iff_mul_le (by omega : 0 < j+2)).mp (by omega)
  have run (f : ℕ → Bool) (t : ℕ) (all : ∀ j < t, f j = true) : scan f t = true := by
    induction t with
    | zero => rfl
    | succ a ih =>
      rw [scan,Bool.and_eq_true]
      exact ⟨all a (by omega),ih (fun j hj => all j (by omega))⟩
  unfold possible
  apply run
  intro j hj
  exact decide_eq_true (check j hj)

def direct (g k n h : ℕ) : Prop :=
  0 < k ∧ 2*h+6 ≤ n ∧ ∃ t ∈ Icc 4 h, ADDepthCount.test g k n h t = true

instance (g k n h : ℕ) : Decidable (direct g k n h) := by unfold direct; infer_instance

variable {C : ℕ → ℕ} {leaf : ℕ → ℕ → Bool}

def paid (C : ℕ → ℕ) (leaf : ℕ → ℕ → Bool) (n h M g k : ℕ) :=
  (!possible g k n h) || ADDepthCharge.test C g k n h M ||
    (decide (h ≤ 10) && decide (direct g k n h)) || leaf g k

def tree (C : ℕ → ℕ) (leaf : ℕ → ℕ → Bool) (n h M : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,g,k => paid C leaf n h M g k
  | f+1,g,k => paid C leaf n h M g k ||
      (tree C leaf n h M f (g+1) k && tree C leaf n h M f (g+1) (bump g k))

variable (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y) (hk : Y.card = 3)
  (hn : 92 ≤ n) (hu : n ≤ 299) (hm : 5 ≤ W.card)
  (p : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
  (can : ∀ g, 6 ≤ g → g ≤ 10 → Can F n c g C)
  (finish : ∀ g k, 6 ≤ g → g ≤ 10 → Valid F c g k → leaf g k = true → F.card ≤ szabo n)

include w hr r hk hn hu hm p enough can finish

private theorem of_paid (lo : 6 ≤ g) (top : g ≤ 10) (v : Valid F c g k)
    (ok : paid C leaf n W.card M g k = true) : F.card ≤ szabo n := by
  simp only [paid,feasible w hr v,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (bill|⟨_,pos,room,t,interval,pass⟩)|done
  · exact ADDepthCharge.from_test w hr r hk hn hu (by omega) (by omega)
      v (can g lo top) p enough bill
  · obtain ⟨a,b⟩ := mem_Icc.mp interval
    exact ADDepthCount.from_test w hr r hk v pos hm room a b pass
  exact finish g k lo top v done

theorem of_tree (lo : 6 ≤ g) (top : g+fuel ≤ 10)
    (bound : k < 2^(g-1)+1) (v : Valid F c g k)
    (ok : tree C leaf n W.card M fuel g k = true) : F.card ≤ szabo n := by
  induction fuel generalizing k g with
  | zero =>
    rw [tree] at ok
    exact of_paid w hr r hk hn hu hm p enough can finish lo (by omega) v ok
  | succ f ih =>
    rw [tree,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with done|⟨a,b⟩
    · exact of_paid w hr r hk hn hu hm p enough can finish lo (by omega) v done
    rcases advance (by omega) bound v with ⟨hi,vi⟩|⟨hi,vi⟩
    · exact ih (by omega : 6 ≤ g+1) (by omega) hi vi a
    exact ih (by omega : 6 ≤ g+1) (by omega) hi vi b

def row (C : ℕ → ℕ) (leaf : ℕ → ℕ → Bool) (n h M : ℕ) :=
  scan (tree C leaf n h M 4 6) 33

theorem of_row (ok : row C leaf n W.card M = true) : F.card ≤ szabo n := by
  obtain ⟨k,hk',v⟩ := ADDepth.classify F c 6
  exact of_tree w hr r hk hn hu hm p enough can finish (by decide : 6 ≤ 6)
    (by decide : 6+4 ≤ 10) hk' v (scan_sound ok hk')

end
end Conjectures.Erdos272.Middle.ADTree
