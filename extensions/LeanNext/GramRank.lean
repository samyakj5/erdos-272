module

public import Conjectures.Erdos272.ReduceRegular24Sum

/-! The incidence rank argument in paper/tex/middle.tex, Lemma lem:compressed.
An integral quadratic identity proves that the column sums determine the
row weights. Counting bounded weightings then gives the rank inequality
as in Conjectures.Erdos272.DescentGramCount. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramRank
open Finset
open scoped BigOperators Classical

variable {G W : Family} {U : Finset Family} {A : Block → Finset Family}
    {bon diag : Block → ℕ} {R : ℕ}

def column (A : Block → Finset Family) (f : ↥G → ℤ) (x : Family) :=
  ∑ T : ↥G, if x ∈ A T.val then f T else 0

def supportSum (f : ↥G → ℤ) (I : Block) :=
  ∑ T : ↥G, if I ⊆ T.val then f T else 0

/-- Apply the Gram decomposition to a single row. -/
theorem row_identity
    (gram : ∀ S ∈ G, ∀ T ∈ G, (A S ∩ A T).card = 1 +
      (∑ I ∈ W, if I ⊆ S ∧ I ⊆ T then bon I else 0) + (if S = T then diag S else 0))
    (f : ↥G → ℤ) (S : ↥G) :
    ∑ x ∈ A S.val, column A f x =
      (∑ T : ↥G, f T) +
      (∑ I ∈ W, if I ⊆ S.val then (bon I : ℤ) * supportSum f I else 0) +
      (diag S.val : ℤ) * f S := by
  have term (T : ↥G) :
      (∑ x ∈ A S.val, if x ∈ A T.val then f T else 0) =
        f T +
        (∑ I ∈ W, if I ⊆ S.val then (bon I : ℤ) * (if I ⊆ T.val then f T else 0) else 0) +
        (if S = T then (diag S.val : ℤ) * f T else 0) := by
    have h : (A S.val).filter (fun x => x ∈ A T.val) = A S.val ∩ A T.val := by
      ext x
      simp
    rw [← sum_filter, h, sum_const, nsmul_eq_mul, gram _ S.property _ T.property]
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_one, add_mul, one_mul, sum_mul]
    refine congrArg₂ (· + ·) (congrArg (f T + ·) ?_) ?_
    · apply sum_congr rfl
      intro I _
      by_cases hs : I ⊆ S.val
      · by_cases ht : I ⊆ T.val <;> simp [hs, ht]
      simp [hs]
    · by_cases he : S = T
      · subst T
        simp
      have hv : S.val ≠ T.val := fun h => he (Subtype.ext h)
      rw [ite_eq_right hv, ite_eq_right he, Nat.cast_zero, zero_mul]
  have bonus :
      (∑ T : ↥G, ∑ I ∈ W,
        if I ⊆ S.val then (bon I : ℤ) * (if I ⊆ T.val then f T else 0) else 0) =
      ∑ I ∈ W, if I ⊆ S.val then (bon I : ℤ) * supportSum f I else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro I _
    by_cases hs : I ⊆ S.val
    · simp only [hs, ite_true, supportSum, mul_sum]
    · simp [hs]
  have diagonal : (∑ T : ↥G, if S = T then (diag S.val : ℤ) * f T else 0) =
      (diag S.val : ℤ) * f S := by
    rw [sum_eq_single S]
    · exact ite_eq_left rfl
    · intro T _ ht
      exact ite_eq_right (Ne.symm ht)
    · simp
  unfold column
  rw [sum_comm]
  simp_rw [term]
  rw [sum_add_distrib, sum_add_distrib, bonus, diagonal]

/-- The three terms correspond to the constant column, the shared windows
and the diagonal residuals in the proof of Lemma lem:compressed. -/
theorem quadratic
    (sub : ∀ S ∈ G, A S ⊆ U)
    (gram : ∀ S ∈ G, ∀ T ∈ G, (A S ∩ A T).card = 1 +
      (∑ I ∈ W, if I ⊆ S ∧ I ⊆ T then bon I else 0) + (if S = T then diag S else 0))
    (f : ↥G → ℤ) (zero : ∀ x ∈ U, column A f x = 0) :
    (∑ S : ↥G, f S)^2 + (∑ I ∈ W, (bon I : ℤ) * (supportSum f I)^2) +
      (∑ S : ↥G, (diag S.val : ℤ) * (f S)^2) = 0 := by
  have weighted (S : ↥G) :
      f S * (∑ T : ↥G, f T) +
      (∑ I ∈ W, (if I ⊆ S.val then f S else 0) * ((bon I : ℤ) * supportSum f I)) +
      (diag S.val : ℤ) * (f S)^2 = 0 := by
    have h : ∑ x ∈ A S.val, column A f x = 0 :=
      sum_eq_zero fun x hx => zero x (sub _ S.property hx)
    rw [row_identity gram] at h
    calc
      _ = f S * ((∑ T : ↥G, f T) +
          (∑ I ∈ W, if I ⊆ S.val then (bon I : ℤ) * supportSum f I else 0) +
          (diag S.val : ℤ) * f S) := by
            rw [mul_add, mul_add]
            refine congrArg₂ (· + ·) (congrArg (f S * (∑ T : ↥G, f T) + ·) ?_) ?_
            · rw [mul_sum]
              apply sum_congr rfl
              intro I _
              by_cases hs : I ⊆ S.val <;> simp [hs]
            · ring
      _ = 0 := by rw [h, mul_zero]
  have bonus :
      (∑ S : ↥G, ∑ I ∈ W,
        (if I ⊆ S.val then f S else 0) * ((bon I : ℤ) * supportSum f I)) =
      ∑ I ∈ W, (bon I : ℤ) * (supportSum f I)^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro I _
    rw [← sum_mul]
    change supportSum f I * ((bon I : ℤ) * supportSum f I) = _
    ring
  have h := sum_eq_zero (s := (univ : Finset ↥G)) (fun S _ => weighted S)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, bonus] at h
  simpa only [sq] using h

theorem squares_nonneg {α : Type} (V : Finset α) (w : α → ℕ) (f : α → ℤ) :
    0 ≤ ∑ x ∈ V, (w x : ℤ) * (f x)^2 :=
  sum_nonneg fun _ _ => mul_nonneg (by omega) (sq_nonneg _)

theorem zero_terms {α : Type} (V : Finset α) (w : α → ℕ) (f : α → ℤ)
    (hle : ∑ x ∈ V, (w x : ℤ) * (f x)^2 ≤ 0)
    (x : α) (hx : x ∈ V) (hp : 0 < w x) : f x = 0 := by
  have h := single_le_sum (f := fun i => (w i : ℤ) * (f i)^2)
    (fun _ _ => mul_nonneg (by omega) (sq_nonneg _)) hx
  by_contra hn
  have hs : 0 < (f x)^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero _ hn))
  exact (mul_pos (show 0 < (w x : ℤ) by omega) hs).not_ge (h.trans hle)

/-- A zero diagonal is allowed when a positive window isolates that row
among the zero-diagonal rows. -/
theorem kernel_zero
    (sub : ∀ S ∈ G, A S ⊆ U)
    (gram : ∀ S ∈ G, ∀ T ∈ G, (A S ∩ A T).card = 1 +
      (∑ I ∈ W, if I ⊆ S ∧ I ⊆ T then bon I else 0) + (if S = T then diag S else 0))
    (iso : ∀ S ∈ G, diag S = 0 → ∃ I ∈ W, 0 < bon I ∧ I ⊆ S ∧
      ∀ T ∈ G, I ⊆ T → diag T = 0 → S = T)
    (f : ↥G → ℤ) (zero : ∀ x ∈ U, column A f x = 0) (S : ↥G) : f S = 0 := by
  have h := quadratic sub gram f zero
  have hc := sq_nonneg (∑ T : ↥G, f T)
  have hb := squares_nonneg W bon (supportSum f)
  have hd := squares_nonneg univ (fun T : ↥G => diag T.val) f
  have vanish (T : ↥G) (hp : 0 < diag T.val) : f T = 0 :=
    zero_terms univ (fun i : ↥G => diag i.val) f (by omega) T (mem_univ T) hp
  by_cases hz : diag S.val = 0
  · obtain ⟨I, hi, hp, hs, hu⟩ := iso _ S.property hz
    have he : supportSum f I = f S := by
      unfold supportSum
      rw [sum_eq_single S]
      · simp [hs]
      · intro T _ hne
        by_cases ht : I ⊆ T.val
        · have hv : diag T.val ≠ 0 := fun ht0 =>
            hne (Subtype.ext (hu _ T.property ht ht0).symm)
          rw [ite_eq_left ht, vanish T (Nat.pos_of_ne_zero hv)]
        exact ite_eq_right ht
      · simp
    rw [← he]
    exact zero_terms W bon (supportSum f) (by omega) I hi hp
  exact vanish S (Nat.pos_of_ne_zero hz)

def digit (A : Block → Finset Family) (f : ↥G → Fin R) (x : Family) :=
  ∑ T : ↥G, if x ∈ A T.val then (f T).val else 0

theorem difference (f g : ↥G → Fin R) (x : Family) (he : digit A f x = digit A g x) :
    column A (fun S : ↥G => ((f S).val : ℤ) - (g S).val) x = 0 := by
  have h : (digit A f x : ℤ) - (digit A g x : ℤ) = 0 := by rw [he, sub_self]
  unfold digit at h
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib] at h
  refine Eq.trans ?_ h
  unfold column
  apply sum_congr rfl
  intro T _
  by_cases ht : x ∈ A T.val <;> simp [ht]

/-- The row count is bounded by the number of compressed incidence columns. -/
theorem bound (G : Family) (U : Finset Family) (A : Block → Finset Family)
    (W : Family) (bon diag : Block → ℕ)
    (sub : ∀ S ∈ G, A S ⊆ U)
    (gram : ∀ S ∈ G, ∀ T ∈ G, (A S ∩ A T).card = 1 +
      (∑ I ∈ W, if I ⊆ S ∧ I ⊆ T then bon I else 0) + (if S = T then diag S else 0))
    (iso : ∀ S ∈ G, diag S = 0 → ∃ I ∈ W, 0 < bon I ∧ I ⊆ S ∧
      ∀ T ∈ G, I ⊆ T → diag T = 0 → S = T) : G.card ≤ U.card := by
  let r := (G.card+1)^U.card+1
  have hr : 0 < r := Nat.succ_pos _
  have lim (f : ↥G → Fin r) (x : Family) : digit A f x < (G.card+1)*r := by
    have ht (S : ↥G) (_ : S ∈ univ) :
        (if x ∈ A S.val then (f S).val else 0) ≤ r := by
      split
      · exact (f S).isLt.le
      exact Nat.zero_le _
    have hu := sum_le_sum ht
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_coe] at hu
    unfold digit
    rw [add_mul, one_mul]
    omega
  let enc (f : ↥G → Fin r) : ↥U → Fin ((G.card+1)*r) := fun x =>
    ⟨digit A f x.val, lim f x.val⟩
  have hinj : Function.Injective enc := by
    intro f g he
    have hh (x : Family) (hx : x ∈ U) : digit A f x = digit A g x :=
      congrArg Fin.val (congrFun he ⟨x,hx⟩)
    funext S
    apply Fin.ext
    have h := kernel_zero sub gram iso (fun T => ((f T).val : ℤ) - (g T).val)
      (fun x hx => difference f g x (hh x hx)) S
    omega
  have hc := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_fin, Fintype.card_fin, mul_pow] at hc
  by_contra! ht
  have hp := (Nat.pow_le_pow_right hr (show U.card+1 ≤ G.card from ht)).trans hc
  rw [pow_succ, mul_comm (r^U.card)] at hp
  have := Nat.le_of_mul_le_mul_right hp (Nat.pow_pos hr)
  unfold r at this
  omega

end Conjectures.Erdos272.Middle.GramRank
