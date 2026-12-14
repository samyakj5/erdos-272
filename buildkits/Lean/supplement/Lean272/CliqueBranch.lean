module

public import Conjectures.Erdos272.Basic

/-!
The deletion groups and ordered exceptions in the twenty-one point certificate.
The child for an occupied exception excludes that vertex and just the earlier
exceptions. An adjacent later exception is still admissible.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.CliqueBranch
open Finset

variable {α : Type*}

/-- Directed adjacency is allowed. A clique requires every ordered pair
of distinct vertices, without any requirement on loops. -/
def Clique (r : α → α → Prop) (K : Finset α) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≠ y → r x y

/-- The upper-bound assertion at a candidate node. -/
def Upper (r : α → α → Prop) (V : Finset α) (b : ℕ) : Prop :=
  ∀ ⦃K⦄, K ⊆ V → Clique r K → K.card ≤ b

theorem firstOrNone (K : Finset α) (xs : List α) :
    (∀ x ∈ xs, x ∉ K) ∨
      ∃ (earlier : List α) (x : α) (later : List α),
        xs = earlier ++ x :: later ∧ x ∈ K ∧ ∀ y ∈ earlier, y ∉ K := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons x xs ih =>
    by_cases hx : x ∈ K
    · exact Or.inr ⟨[], x, xs, rfl, hx, by simp⟩
    rcases ih with miss | ⟨earlier, y, later, he, hy, hmiss⟩
    · left
      intro z hz
      rcases List.mem_cons.mp hz with rfl | ht
      · exact hx
      exact miss z ht
    · right
      refine ⟨x :: earlier, y, later, ?_, hy, ?_⟩
      · rw [he, List.cons_append]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | ht
      · exact hx
      exact hmiss z ht

variable [DecidableEq α]

/-- Remove a list from the current candidates in the verifier's order. -/
def residual : Finset α → List α → Finset α
  | V, [] => V
  | V, x :: xs => residual (V.erase x) xs

theorem mem_residual {V : Finset α} {xs : List α} {y : α} :
    y ∈ residual V xs ↔ y ∈ V ∧ y ∉ xs := by
  induction xs generalizing V with
  | nil => simp [residual]
  | cons x xs ih =>
    rw [residual, ih, mem_erase, List.mem_cons, not_or]
    exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩

/-- Candidates after accepting x as the first occupied exception. -/
def child (r : α → α → Prop) [DecidableRel r] (V : Finset α)
    (earlier : List α) (x : α) : Finset α :=
  ((residual V earlier).erase x).filter (r x)

/-- One shared child for all possible first hits of a deletion group. -/
def pooled (r : α → α → Prop) [DecidableRel r] : Finset α → List α → Finset α
  | _, [] => ∅
  | V, x :: xs => ((V.erase x).filter (r x)) ∪ pooled r (V.erase x) xs

variable {r : α → α → Prop} [DecidableRel r] {V K : Finset α}
  {earlier later xs : List α} {x : α} {b : ℕ}

theorem mem_child {y : α} :
    y ∈ child r V earlier x ↔ y ∈ V ∧ y ∉ earlier ∧ y ≠ x ∧ r x y := by
  rw [child, mem_filter, mem_erase, mem_residual]
  exact ⟨fun h => ⟨h.1.2.1, h.1.2.2, h.1.1, h.2⟩,
    fun h => ⟨⟨h.2.2.1, h.1, h.2.1⟩, h.2.2.2⟩⟩

/-- A clique either survives in full or is the union of its first hit and
a clique in that hit's child. This holds even without validating distinctness. -/
theorem descend (xs : List α) (hsub : K ⊆ V) (hc : Clique r K) :
    K ⊆ residual V xs ∨
      ∃ (pre : List α) (a : α) (post : List α),
        xs = pre ++ a :: post ∧ a ∈ K ∧ a ∉ pre ∧
        K.erase a ⊆ child r V pre a ∧ Clique r (K.erase a) := by
  rcases firstOrNone K xs with miss | ⟨pre, a, post, he, ha, hpre⟩
  · left
    intro y hy
    exact mem_residual.mpr ⟨hsub hy, fun h => miss y h hy⟩
  right
  refine ⟨pre, a, post, he, ha, fun h => hpre a h ha, ?_, ?_⟩
  · intro y hy
    obtain ⟨hne, hyK⟩ := mem_erase.mp hy
    exact mem_child.mpr ⟨hsub hyK, fun h => hpre y h hyK, hne, hc ha hyK hne.symm⟩
  · intro y hy z hz hne
    exact hc (mem_erase.mp hy).2 (mem_erase.mp hz).2 hne

/-- The exceptional-orbit rule. The residual target is unchanged and each
first-hit child can spend one less. Only feasible first hits need a bound. -/
theorem firstHit (miss : Upper r (residual V xs) (b + 1))
    (hit : ∀ (pre : List α) (a : α) (post : List α),
      xs = pre ++ a :: post → a ∈ V → a ∉ pre → Upper r (child r V pre a) b) :
    Upper r V (b + 1) := by
  intro K hsub hc
  rcases descend xs hsub hc with h | ⟨pre, a, post, he, ha, hpre, hs, hd⟩
  · exact miss h hc
  have hcard := hit pre a post he (hsub ha) hpre hs hd
  rw [card_erase_of_mem ha] at hcard
  omega

theorem child_subset_pooled :
    child r V earlier x ⊆ pooled r V (earlier ++ x :: later) := by
  induction earlier generalizing V with
  | nil =>
    intro y hy
    rw [List.nil_append, pooled]
    exact mem_union.mpr (Or.inl hy)
  | cons a pre ih =>
    intro y hy
    rw [List.cons_append, pooled]
    exact mem_union.mpr (Or.inr ((ih (V := V.erase a)) hy))

/-- The ordinary deletion-group rule uses one bound for a union of children.
No vertex weight or disjointness of the children is needed. -/
theorem deletionGroup (miss : Upper r (residual V xs) (b + 1))
    (hit : Upper r (pooled r V xs) b) : Upper r V (b + 1) := by
  apply firstHit miss
  intro pre a post he _ _ K hs hc
  rw [he] at hit
  exact hit (hs.trans child_subset_pooled) hc

/-- A proof tree may alternate shared deletion groups with individual
exceptions and terminate at any independently certified leaf. -/
inductive Tree (r : α → α → Prop) [DecidableRel r]
    (leaf : Finset α → ℕ → Prop) : Finset α → ℕ → Prop where
  | stop {W t} : leaf W t → Tree r leaf W t
  | group {W t} (ys : List α) :
      Tree r leaf (residual W ys) (t + 1) →
      Tree r leaf (pooled r W ys) t → Tree r leaf W (t + 1)
  | split {W t} (ys : List α) :
      Tree r leaf (residual W ys) (t + 1) →
      (∀ (pre : List α) (a : α) (post : List α),
        ys = pre ++ a :: post → a ∈ W → a ∉ pre → Tree r leaf (child r W pre a) t) →
      Tree r leaf W (t + 1)

theorem Tree.sound {leaf : Finset α → ℕ → Prop}
    (h : Tree r leaf V b) (cert : ∀ W t, leaf W t → Upper r W t) :
    Upper r V b := by
  induction h with
  | stop hleaf => exact cert _ _ hleaf
  | group _ _ _ hmiss hhit => exact deletionGroup hmiss hhit
  | split _ _ _ hmiss hhit => exact firstHit hmiss hhit

open scoped Classical

/-- Intersection adjacency on the project's blocks. Off the diagonal its
clique predicate is definitionally the project's Good predicate. -/
def adjacent (S T : Block) : Prop := AP (S ∩ T)

/-- Apply a root proof at target 216 to an arbitrary family on 21 points.
The proof tree and validity of its leaf test remain explicit inputs. -/
theorem twentyOne {leaf : Family → ℕ → Prop}
    (tree : Tree adjacent leaf (board 21).powerset 216)
    (cert : ∀ W t, leaf W t → Upper adjacent W t)
    {F : Family} (hin : Inside 21 F) (hg : Good F) : F.card ≤ 216 := by
  have sub : F ⊆ (board 21).powerset := fun _ h => mem_powerset.mpr (hin h)
  exact tree.sound cert sub hg

end Conjectures.Erdos272.Middle.CliqueBranch
