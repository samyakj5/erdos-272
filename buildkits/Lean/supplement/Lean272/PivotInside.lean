module

public import Conjectures.Erdos272.ReduceSecond
public import Conjectures.Erdos272.Mirror

/-! Common hull pivots (mid:forced) and reflection for the zero-based endpoint tests.
The pivot ranges over all members, even when no ordinary interval is measured. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PivotInside
open Finset WorstPoint

variable {n : ℕ} {F : Family} {p c u : ℤ} {B Y : Block}

/-- Every pivot is on the board once any one member has both endpoints. -/
theorem on_board (hb : Inside n F) (hp : Pivot F p) (hB : B ∈ F) (hne : B.Nonempty) :
    p ∈ board n := by
  exact mem_board.mpr ⟨(mem_board.mp (hb hB (lo_mem hne))).1.trans (hp hB).1,
    (hp hB).2.trans (mem_board.mp (hb hB (hi_mem hne))).2⟩

/-- The full set of pivots is a nonempty interval between two attained endpoints.
The two extremizing members may coincide. -/
theorem pivot_interval (hg : Good F) (hb : Inside n F) (hm : 2 ≤ F.card) :
    ∃ S ∈ F, ∃ T ∈ F, lo S ≤ hi T ∧ Icc (lo S) (hi T) ⊆ board n ∧
      ∀ x : ℤ, Pivot F x ↔ x ∈ Icc (lo S) (hi T) := by
  have hne : F.Nonempty := card_pos.mp (by omega)
  obtain ⟨S, hs, hp⟩ := hg.pivot hne (fun _ h => hg.ne hm h)
  obtain ⟨T, ht, hmin⟩ := exists_min_image F hi hne
  have iff_p (x : ℤ) : Pivot F x ↔ x ∈ Icc (lo S) (hi T) := by
    constructor
    · intro h
      exact mem_Icc.mpr ⟨(h hs).1, (h ht).2⟩
    intro hx U hu
    obtain ⟨hl, hr⟩ := mem_Icc.mp hx
    exact ⟨(hp hu).1.trans hl, hr.trans (hmin U hu)⟩
  refine ⟨S, hs, T, ht, (hp ht).2, ?_, iff_p⟩
  intro x hx
  exact on_board hb ((iff_p x).mpr hx) hs (hg.ne hm hs)

/-- Interval Helly on the entire family, with a board-valued witness. -/
theorem exists_pivot (hg : Good F) (hb : Inside n F) (hm : 2 ≤ F.card) :
    ∃ p ∈ board n, Pivot F p := by
  obtain ⟨S, hs, hp⟩ := hg.pivot (card_pos.mp (by omega)) (fun _ h => hg.ne hm h)
  exact ⟨lo S, hb hs (lo_mem (hg.ne hm hs)), hp⟩

/-- With zero-based p, the corresponding integer in the kernel is p+1. -/
theorem exists_index (hg : Good F) (hb : Inside n F) (hm : 2 ≤ F.card) :
    ∃ i : ℕ, i < n ∧ Pivot F ((i : ℤ) + 1) := by
  obtain ⟨x, hx, hp⟩ := exists_pivot hg hb hm
  obtain ⟨hl, hr⟩ := mem_board.mp hx
  refine ⟨(x - 1).toNat, by omega, ?_⟩
  rwa [show ((x - 1).toNat : ℤ) + 1 = x by omega]

/-- Reflect the pivot of the whole family, without assuming any member is a line. -/
theorem reflect_pivot (hg : Good F) (hm : 2 ≤ F.card) (hp : Pivot F p) (n : ℕ) :
    Pivot (reflect n F) (mirror n p) := by
  intro S hs
  have ht := mem_reflect.mp hs
  have hn := hg.ne hm ht
  obtain ⟨hl, hr⟩ := hp ht
  have h₁ := le_hi (mem_reflected.mp (lo_mem hn))
  have h₂ := lo_le (mem_reflected.mp (hi_mem hn))
  unfold mirror at h₁ h₂ ⊢
  omega

theorem reflect_index {i : ℕ} (hg : Good F) (hm : 2 ≤ F.card)
    (hi : i < n) (hp : Pivot F ((i : ℤ) + 1)) :
    Pivot (reflect n F) (((n - 1 - i : ℕ) : ℤ) + 1) := by
  rw [show ((n - 1 - i : ℕ) : ℤ) + 1 = mirror n ((i : ℤ) + 1) by
    unfold mirror
    omega]
  exact reflect_pivot hg hm hp n

/-- Transport both the minimum and the avoiding members for every other point. -/
theorem reflect_witness (w : Witness F n c B) :
    Witness (reflect n F) n (mirror n c) (reflected n B) := by
  refine ⟨w.good.reverse n, w.inside.reverse, ?_, mirror_board.mpr w.point, ?_, ?_, ?_, ?_⟩
  · rw [reflect_card]
    exact w.many
  · rw [avoids_reverse]
    exact mem_image.mpr ⟨B, w.misses, rfl⟩
  · intro S hs
    rw [avoids_reverse] at hs
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hs
    rw [reflected_card, reflected_card]
    exact w.lower T ht
  · intro x
    obtain ⟨T, ht, hm, hle⟩ := w.others (mirror n x)
    refine ⟨reflected n T, mem_image.mpr ⟨T, ht, rfl⟩, fun hx => hm (mem_reflected.mp hx), ?_⟩
    rw [reflected_card, reflected_card]
    exact hle
  rw [reflected_card]
  exact w.two

theorem reflect_second (r : Second F c u Y) (n : ℕ) :
    Second (reflect n F) (mirror n c) (mirror n u) (reflected n Y) := by
  refine ⟨fun h => r.diff (Function.LeftInverse.injective (mirror_mirror n) h), ?_, ?_, ?_⟩
  · rw [avoids_reverse]
    exact mem_image.mpr ⟨Y, r.misses, rfl⟩
  · intro S hs
    rw [avoids_reverse] at hs
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hs
    rw [reflected_card, reflected_card]
    exact r.lower T ht
  intro x hx
  have hxc : mirror n x ≠ c := by
    intro he
    apply hx
    rw [← he, mirror_mirror]
  obtain ⟨T, ht, hm, hle⟩ := r.rest (mirror n x) hxc
  refine ⟨reflected n T, mem_image.mpr ⟨T, ht, rfl⟩, fun hy => hm (mem_reflected.mp hy), ?_⟩
  rw [reflected_card, reflected_card]
  exact hle

/-- It suffices to check the left half of the first-point indices and the full
range of pivot indices. The two avoider sizes are unchanged. No orientation
restriction is imposed on the second point or on its position relative to p. -/
theorem oriented_bound {m : ℕ} (w : Witness F n c B) (r : Second F c u Y)
    (check : ∀ (G : Family) (a i : ℕ) (v : ℤ) (D Z : Block),
      a ≤ (n - 1) / 2 → i < n → Pivot G ((i : ℤ) + 1) →
      Witness G n ((a : ℤ) + 1) D → Second G ((a : ℤ) + 1) v Z →
      D.card = B.card → Z.card = Y.card → G.card ≤ m) :
    F.card ≤ m := by
  obtain ⟨i, hi, hp⟩ := exists_index w.good w.inside w.many
  obtain ⟨hl, hr⟩ := mem_board.mp w.point
  by_cases h : 2 * c ≤ (n : ℤ) + 1
  · have he : ((c - 1).toNat : ℤ) + 1 = c := by omega
    apply check F (c - 1).toNat i u B Y (by omega) hi hp
    · rwa [he]
    · rwa [he]
    · rfl
    · rfl
  have he : (((n : ℤ) - c).toNat : ℤ) + 1 = mirror n c := by
    unfold mirror
    omega
  rw [← reflect_card n F]
  apply check (reflect n F) ((n : ℤ) - c).toNat (n - 1 - i)
    (mirror n u) (reflected n B) (reflected n Y) (by omega) (by omega)
    (reflect_index w.good w.many hi hp)
  · rw [he]
    exact reflect_witness w
  · rw [he]
    exact reflect_second r n
  · exact reflected_card n B
  · exact reflected_card n Y

end Conjectures.Erdos272.Middle.PivotInside
