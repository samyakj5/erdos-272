module

public import Lean272.WitnessSplit

/-! The incidence identity of Lemma lg:witness.
The classes are actual finite subfamilies of the exact level, including
ordinary rows. No choice of representatives or ordering of the board
is needed. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramClasses
open Finset WitnessSplit
open scoped Classical BigOperators

variable {n k : ℕ} {F D : Family} {S T : Block}

/-- The class label of a row, represented by the entire class. -/
def part (F : Family) (k : ℕ) (S : Block) : Family :=
  (level F k).filter fun T => S = T ∨ (S ∩ T).card = k - 1

def classes (F : Family) (k : ℕ) : Finset Family :=
  (level F k).image (part F k)

theorem mem_part : T ∈ part F k S ↔
    T ∈ level F k ∧ (S = T ∨ (S ∩ T).card = k - 1) := mem_filter

theorem self_mem (hs : S ∈ level F k) : S ∈ part F k S :=
  mem_part.mpr ⟨hs, .inl rfl⟩

theorem part_mem (hs : S ∈ level F k) : part F k S ∈ classes F k :=
  mem_image.mpr ⟨S, hs, rfl⟩

/-- Equality of labels is exactly equality or overlap in all but one point.
The only geometric input in this equivalence is transitivity. -/
theorem part_eq_iff (hk : 4 ≤ k) (extreme : NoSplit F k)
    (hs : S ∈ level F k) (ht : T ∈ level F k) :
    part F k S = part F k T ↔ S = T ∨ (S ∩ T).card = k - 1 := by
  constructor
  · intro e
    have h : T ∈ part F k S := e.symm ▸ self_mem ht
    exact (mem_part.mp h).2
  · intro h
    have h' : T = S ∨ (T ∩ S).card = k - 1 := by
      rcases h with he | he
      · exact .inl he.symm
      · exact .inr ((congrArg card (inter_comm T S)).trans he)
    ext U
    rw [mem_part, mem_part]
    exact ⟨fun ⟨hu, q⟩ => ⟨hu, near_trans hk extreme ht hs hu h' q⟩,
           fun ⟨hu, q⟩ => ⟨hu, near_trans hk extreme hs ht hu h q⟩⟩

theorem class_of_member (hk : 4 ≤ k) (extreme : NoSplit F k)
    (hd : D ∈ classes F k) (hs : S ∈ D) : D = part F k S := by
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hd
  obtain ⟨hs', h⟩ := mem_part.mp hs
  exact (part_eq_iff hk extreme ht hs').mpr h

theorem unique_class (hk : 4 ≤ k) (extreme : NoSplit F k) (hs : S ∈ level F k) :
    ∃! D, D ∈ classes F k ∧ S ∈ D :=
  ⟨part F k S, ⟨part_mem hs, self_mem hs⟩,
    fun _ h => class_of_member hk extreme h.1 h.2⟩

/-- Intersection entries, prior to restricting the ambient board. -/
theorem gram_entry (hk : 4 ≤ k) (extreme : NoSplit F k)
    (hs : S ∈ level F k) (ht : T ∈ level F k) :
    (S ∩ T).card = 1 + (if part F k S = part F k T then k - 2 else 0) +
      (if S = T then 1 else 0) := by
  by_cases h : S = T
  · subst T
    rw [inter_self, (mem_level.mp hs).2, ite_eq_left rfl, ite_eq_left rfl]
    omega
  rw [ite_eq_right h]
  by_cases e : part F k S = part F k T
  · rw [ite_eq_left e]
    have htop := ((part_eq_iff hk extreme hs ht).mp e).resolve_left h
    omega
  rw [ite_eq_right e]
  have hlow := (extreme S hs T ht h).resolve_right
    (fun htop => e ((part_eq_iff hk extreme hs ht).mpr (.inr htop)))
  omega

/-- A label map usable directly by an abstract Gram bound. -/
theorem gram_entries (hk : 4 ≤ k) (extreme : NoSplit F k) :
    ∃ c : Block → Family, ∀ S ∈ level F k, ∀ T ∈ level F k,
      (S ∩ T).card = 1 + (if c S = c T then k - 2 else 0) +
        (if S = T then 1 else 0) :=
  ⟨part F k, fun _ hs _ ht => gram_entry hk extreme hs ht⟩

def incidence (S : Block) (x : ℤ) : ℕ := if x ∈ S then 1 else 0

theorem incidence_dot (hs : S ⊆ board n) :
    ∑ x ∈ board n, incidence S x * incidence T x = (S ∩ T).card := by
  have hf : (board n).filter (fun x => x ∈ S ∩ T) = S ∩ T := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨hs (mem_inter.mp h).1, h⟩⟩
  calc
    _ = ∑ x ∈ board n, if x ∈ S ∩ T then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h : x ∈ S <;> simp [incidence, h]
    _ = _ := by rw [← sum_filter, hf, sum_const, smul_eq_mul, mul_one]

/-- The extended principal all-ones blocks add without multiplicity. -/
theorem block_sum (hk : 4 ≤ k) (extreme : NoSplit F k)
    (hs : S ∈ level F k) (ht : T ∈ level F k) :
    (∑ D ∈ classes F k, if S ∈ D ∧ T ∈ D then (1 : ℕ) else 0) =
      if part F k S = part F k T then 1 else 0 := by
  rw [sum_eq_single (part F k S)]
  · have h : T ∈ part F k S ↔ part F k S = part F k T := by
      rw [mem_part, and_iff_right ht, part_eq_iff hk extreme hs ht]
    simp only [self_mem hs, true_and, h]
  · intro D hd ne
    exact ite_eq_right (fun h => ne (class_of_member hk extreme hd h.1))
  · intro h
    exact (h (part_mem hs)).elim

/-- Literal pointwise form of I + J + (k−2) ∑ D, J_D. -/
theorem incidence_gram (inside : Inside n F) (hk : 4 ≤ k) (extreme : NoSplit F k)
    (hs : S ∈ level F k) (ht : T ∈ level F k) :
    ∑ x ∈ board n, incidence S x * incidence T x =
      (if S = T then 1 else 0) + 1 +
      (k - 2) * ∑ D ∈ classes F k, if S ∈ D ∧ T ∈ D then 1 else 0 := by
  rw [incidence_dot (inside (mem_level.mp hs).1), gram_entry hk extreme hs ht,
    block_sum hk extreme hs ht]
  by_cases e : part F k S = part F k T
  · rw [ite_eq_left e, ite_eq_left e, mul_one]
    omega
  rw [ite_eq_right e, ite_eq_right e, mul_zero]
  omega

/-- A single invocation covers both the single and mixed alternatives.
It also supplies the lower threshold on the unmeasured remainder. -/
theorem remaining_cases (good : Good F) (inside : Inside n F) (hk : 4 ≤ k)
    (h : ¬ First F k) :
    NoShort F k ∧ (∀ S ∈ level F k, ∃! D, D ∈ classes F k ∧ S ∈ D) ∧
      ∀ S ∈ level F k, ∀ T ∈ level F k,
        ∑ x ∈ board n, incidence S x * incidence T x =
          (if S = T then 1 else 0) + 1 +
          (k - 2) * ∑ D ∈ classes F k, if S ∈ D ∧ T ∈ D then 1 else 0 := by
  have extreme : NoSplit F k := no_split good (fun mid => h (.inr mid))
  exact ⟨fun E he => le_of_not_gt (fun lt => h (.inl ⟨E, he, lt⟩)),
    fun _ hs => unique_class hk extreme hs,
    fun _ hs _ ht => incidence_gram inside hk extreme hs ht⟩

end Conjectures.Erdos272.Middle.GramClasses
