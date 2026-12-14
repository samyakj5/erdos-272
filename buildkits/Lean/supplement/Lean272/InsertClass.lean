module

public import Conjectures.Erdos272.Basic

/-! Updating the incompatible classes in the twenty-one point certificate.
A trace is in insertion order, so its head is processed first. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.InsertClass
open Finset
open scoped Classical
noncomputable section

variable {α : Type*}

/-- No insertion along this trace deletes the vertex. -/
def Clear (adj : α → α → Prop) (x : α) (xs : List α) : Prop :=
  ∀ y ∈ xs, ¬adj y x

/-- The last insertion of x has no deleting neighbour after it. -/
def LastLive (adj : α → α → Prop) (x : α) (xs : List α) : Prop :=
  ∃ pre post : List α, xs = pre ++ x :: post ∧ x ∉ post ∧ Clear adj x post

variable {adj : α → α → Prop} {x y : α} {xs : List α}

theorem clear_cons :
    Clear adj x (y :: xs) ↔ ¬adj y x ∧ Clear adj x xs := by
  constructor
  · intro h
    exact ⟨h y (List.mem_cons.mpr (Or.inl rfl)),
      fun z hz => h z (List.mem_cons.mpr (Or.inr hz))⟩
  · rintro ⟨hy, ht⟩ z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact hy
    · exact ht z h

theorem lastLive_cons :
    LastLive adj x (y :: xs) ↔
      LastLive adj x xs ∨ (x = y ∧ x ∉ xs ∧ Clear adj x xs) := by
  constructor
  · rintro ⟨pre, post, he, hn, hc⟩
    cases pre with
    | nil =>
      change y :: xs = x :: post at he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      exact Or.inr ⟨rfl, hn, hc⟩
    | cons z pre =>
      change y :: xs = z :: (pre ++ x :: post) at he
      exact Or.inl ⟨pre, post, (List.cons.inj he).2, hn, hc⟩
  · rintro (⟨pre, post, he, hn, hc⟩ | ⟨rfl, hn, hc⟩)
    · exact ⟨y :: pre, post, congrArg (List.cons y) he, hn, hc⟩
    · exact ⟨[], xs, rfl, hn, hc⟩

theorem lastLive_mem (h : LastLive adj x xs) : x ∈ xs := by
  obtain ⟨pre, post, he, _, _⟩ := h
  rw [he]
  simp

theorem lastLive_of_clear (hx : x ∈ xs) (hc : Clear adj x xs) :
    LastLive adj x xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have ht := (clear_cons.mp hc).2
    apply lastLive_cons.mpr
    by_cases hm : x ∈ ys
    · exact Or.inl (ih hm ht)
    · exact Or.inr ⟨(List.mem_cons.mp hx).resolve_right hm, hm, ht⟩

/-- Two purported last occurrences have the same prefix and suffix.
No assumption of distinct trace entries is used. -/
theorem last_split_unique {l r l' r' : List α}
    (h : l ++ x :: r = l' ++ x :: r') (hn : x ∉ r) (hn' : x ∉ r') :
    l = l' ∧ r = r' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil =>
      change x :: r = x :: r' at h
      exact ⟨rfl, (List.cons.inj h).2⟩
    | cons z zs =>
      change x :: r = z :: (zs ++ x :: r') at h
      exact (hn (by rw [(List.cons.inj h).2]; simp)).elim
  | cons y ys ih =>
    cases l' with
    | nil =>
      change y :: (ys ++ x :: r) = x :: r' at h
      exact (hn' (by rw [← (List.cons.inj h).2]; simp)).elim
    | cons z zs =>
      change y :: (ys ++ x :: r) = z :: (zs ++ x :: r') at h
      obtain ⟨hy, ht⟩ := List.cons.inj h
      obtain ⟨hp, hr⟩ := ih (l' := zs) ht
      exact ⟨by rw [hy, hp], hr⟩

section Updates
variable [DecidableEq α] {C : Finset α}

/-- Delete the inserted vertex's neighbours and adjoin the vertex itself. -/
def step (adj : α → α → Prop) (C : Finset α) (y : α) : Finset α :=
  insert y (C.filter (fun x => ¬adj y x))

theorem mem_step :
    x ∈ step adj C y ↔ x = y ∨ (x ∈ C ∧ ¬adj y x) := by
  rw [step, mem_insert, mem_filter]

/-- The graph convention of testing adjacency only at distinct vertices
gives the same update as the unguarded compatibility test. -/
theorem step_distinct (adj : α → α → Prop) :
    step (fun a b => a ≠ b ∧ adj a b) = step adj := by
  funext D v
  apply Finset.ext
  intro a
  rw [mem_step, mem_step]
  by_cases he : a = v
  · exact iff_of_true (Or.inl he) (Or.inl he)
  · constructor
    · rintro (h | ⟨ha, hn⟩)
      · exact Or.inl h
      · exact Or.inr ⟨ha, fun h => hn ⟨Ne.symm he, h⟩⟩
    · rintro (h | ⟨ha, hn⟩)
      · exact Or.inl h
      · exact Or.inr ⟨ha, fun h => hn h.2⟩

/-- Exact membership, including a deletion followed by a reinsertion. -/
theorem mem_run :
    x ∈ xs.foldl (step adj) C ↔ (x ∈ C ∧ Clear adj x xs) ∨ LastLive adj x xs := by
  induction xs generalizing C with
  | nil =>
    constructor
    · exact fun hx => Or.inl ⟨hx, by intro z hz; simp at hz⟩
    · rintro (⟨h, _⟩ | h)
      · exact h
      · have hm := lastLive_mem h
        simp at hm
  | cons v vs ih =>
    rw [List.foldl_cons, ih, mem_step, clear_cons, lastLive_cons]
    constructor
    · rintro (⟨h, ht⟩ | hl)
      · rcases h with he | ⟨hx, hn⟩
        · by_cases hm : x ∈ vs
          · exact Or.inr (Or.inl (lastLive_of_clear hm ht))
          · exact Or.inr (Or.inr ⟨he, hm, ht⟩)
        · exact Or.inl ⟨hx, hn, ht⟩
      · exact Or.inr (Or.inl hl)
    · rintro (⟨hx, hn, ht⟩ | hl | ⟨he, _, ht⟩)
      · exact Or.inl ⟨Or.inr ⟨hx, hn⟩, ht⟩
      · exact Or.inr hl
      · exact Or.inl ⟨Or.inl he, ht⟩

/-- Implicit contributions surviving all deletions. -/
def kept (adj : α → α → Prop) (C : Finset α) (us : List α) : Finset α :=
  C.filter (fun x => Clear adj x us)

/-- Explicit contributions after suppressing those already counted implicitly. -/
def added (adj : α → α → Prop) (C : Finset α) (us : List α) : Finset α :=
  us.toFinset.filter (fun x => x ∉ kept adj C us ∧ LastLive adj x us)

omit [DecidableEq α] in
theorem mem_kept : x ∈ kept adj C xs ↔ x ∈ C ∧ Clear adj x xs := by
  rw [kept, mem_filter]

theorem mem_added :
    x ∈ added adj C xs ↔ x ∉ kept adj C xs ∧ LastLive adj x xs := by
  rw [added, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mpr (lastLive_mem h.2), h⟩⟩

theorem disjoint_counts : Disjoint (kept adj C xs) (added adj C xs) := by
  exact Finset.disjoint_left.mpr fun _ hk ha => (mem_added.mp ha).1 hk

theorem run_eq_counts :
    xs.foldl (step adj) C = kept adj C xs ∪ added adj C xs := by
  apply Finset.ext
  intro a
  rw [mem_run, ← mem_kept, mem_union, mem_added]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hk : a ∈ kept adj C xs
      · exact Or.inl hk
      · exact Or.inr ⟨hk, h⟩
  · rintro (h | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h

theorem card_run :
    (xs.foldl (step adj) C).card = (kept adj C xs).card + (added adj C xs).card := by
  rw [run_eq_counts, card_union_of_disjoint disjoint_counts]

/-- The explicit pass of finish, with masks already counted in skip.
Only the last occurrence of a mask may emit an incidence. -/
def emit (adj : α → α → Prop) (skip : Finset α) : List α → List α
  | [] => []
  | v :: vs =>
    if v ∉ skip ∧ v ∉ vs ∧ Clear adj v vs then v :: emit adj skip vs
    else emit adj skip vs

theorem mem_emit {skip : Finset α} :
    x ∈ emit adj skip xs ↔ x ∉ skip ∧ LastLive adj x xs := by
  induction xs with
  | nil =>
    constructor
    · simp [emit]
    · intro h
      have hm := lastLive_mem h.2
      simp at hm
  | cons v vs ih =>
    rw [emit, lastLive_cons]
    by_cases hv : v ∉ skip ∧ v ∉ vs ∧ Clear adj v vs
    · rw [ite_eq_left hv, List.mem_cons, ih]
      constructor
      · rintro (he | ⟨hn, hl⟩)
        · subst x
          exact ⟨hv.1, Or.inr ⟨rfl, hv.2⟩⟩
        · exact ⟨hn, Or.inl hl⟩
      · rintro ⟨hn, hl | ⟨he, _⟩⟩
        · exact Or.inr ⟨hn, hl⟩
        · exact Or.inl he
    · rw [ite_eq_right hv, ih]
      constructor
      · exact fun h => ⟨h.1, Or.inl h.2⟩
      · rintro ⟨hn, hl | ⟨he, ht⟩⟩
        · exact ⟨hn, hl⟩
        · subst x
          exact (hv ⟨hn, ht⟩).elim

theorem emit_nodup (adj : α → α → Prop) (skip : Finset α) (us : List α) :
    (emit adj skip us).Nodup := by
  induction us with
  | nil => simp [emit]
  | cons v vs ih =>
    rw [emit]
    split
    · rename_i h
      exact List.nodup_cons.mpr
        ⟨fun he => h.2.1 (lastLive_mem (mem_emit.mp he).2), ih⟩
    · exact ih

theorem emit_eq_added :
    (emit adj (kept adj C xs) xs).toFinset = added adj C xs := by
  apply Finset.ext
  intro a
  rw [List.mem_toFinset, mem_emit, mem_added]

/-- For adj X Y := AP (X ∩ Y), the fold is exactly the fold in
FractionalCover.Recipe.masks. Each vertex is reported at most once even
before the explicit list is converted to a finite set. -/
theorem finish (adj : α → α → Prop) (C : Finset α) (us : List α) :
    let k := kept adj C us
    let es := emit adj k us
    es.Nodup ∧ Disjoint k es.toFinset ∧ us.foldl (step adj) C = k ∪ es.toFinset := by
  dsimp only
  refine ⟨emit_nodup _ _ _, ?_⟩
  rw [emit_eq_added]
  exact ⟨disjoint_counts, run_eq_counts⟩

end Updates

end
end Conjectures.Erdos272.Middle.InsertClass
