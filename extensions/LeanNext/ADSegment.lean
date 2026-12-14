module

public import LeanNext.UnequalOpenings
public import LeanNext.ReducedPairs

/-! paper/tex/pairs.tex, Lemma lem:pairs-ordinary and the first case
of Lemma lem:pairs-graph in Proposition prop:pairs-long. In a
counterexample two consecutive positions cannot both be common to
all avoiders. A member missing the middle of an occupied interval
must miss at least half the positions of its centred even diameter. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADSegment
open Finset WorstPoint UnequalOpenings
open scoped Classical

variable {F : Family} {B J S : Block} {n : ℕ} {c : ℤ}

/-- Inside a segment of size 2t+1, an arithmetic progression missing
the middle has at most t+1 terms. -/
theorem segment_cap {x : ℤ} {t : ℕ} (line : AP S)
    (sub : S ⊆ Icc (x-(t:ℤ)) (x+t)) (miss : x ∉ S) : S.card ≤ t+1 := by
  obtain ⟨d,h⟩ := line
  have lower := (mem_Icc.mp (sub (lo_mem h.ne))).1
  have upper := (mem_Icc.mp (sub (hi_mem h.ne))).2
  have width := h.width
  by_cases one : d = 1
  · subst d
    rw [Nat.cast_one,mul_one] at width
    rw [h.interval,mem_Icc] at miss
    omega
  have pos := h.pos
  have card := card_pos.mpr h.ne
  have scale := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ d by omega)
    (show 0 ≤ (S.card : ℤ) - 1 by omega)
  omega

theorem holes {x : ℤ} {t : ℕ} (w : Witness F n c B)
    (hj : J ∈ avoids (ordinary F) c) (seg : Icc (x-(t:ℤ)) (x+t) ⊆ J)
    (hs : S ∈ avoids F c) (miss : x ∉ S) :
    t ≤ (Icc (x-(t:ℤ)) (x+t) \ S).card := by
  let I := Icc (x-(t:ℤ)) (x+t)
  have hx : x ∈ I := mem_Icc.mpr (by omega)
  have ne : J ≠ S := fun eq => miss (eq ▸ seg hx)
  have ap := w.good (ordinary_sub F c hj) (avoids_sub F c hs) ne
  have cap : (I ∩ S).card ≤ t+1 := by
    by_cases existsPoint : (I ∩ S).Nonempty
    · have apI : AP I := (ap_Icc (by omega : x-(t:ℤ) ≤ x+t)).ap
      have eq : I ∩ (J ∩ S) = I ∩ S := by
        ext z
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,seg h.1,h.2⟩⟩
      have joint := apI.inter ap (show (I ∩ (J ∩ S)).Nonempty by
        rw [eq]
        exact existsPoint)
      rw [eq] at joint
      exact segment_cap (x := x) joint inter_subset_left (fun hx => miss (mem_inter.mp hx).2)
    rw [not_nonempty_iff_eq_empty.mp existsPoint,card_empty]
    exact Nat.zero_le _
  have total : I.card = 2*t+1 := by unfold I; rw [Int.card_Icc]; omega
  have eq : I \ S = I \ (I ∩ S) := by
    ext z
    simp only [mem_sdiff,mem_inter]
    tauto
  change t ≤ (I \ S).card
  rw [eq]
  have := card_sdiff_add_card_eq_card (show I ∩ S ⊆ I from inter_subset_left)
  omega

/-- Among two adjacent board positions, some avoider omits at least
one. This uses the nonunit step of the actual common progression. -/
theorem missing {x : ℤ} (w : Witness F n c B) (big : szabo n < F.card)
    (hx : x ∈ board n) (hy : x+1 ∈ board n) :
    ∃ z ∈ Icc x (x+1), ∃ S ∈ avoids F c, z ∉ S := by
  by_contra! shared
  have a : x ∈ available F c n :=
    mem_available.mpr ⟨hx,shared x (mem_Icc.mpr (by omega))⟩
  have b : x+1 ∈ available F c n :=
    mem_available.mpr ⟨hy,shared (x+1) (mem_Icc.mpr (by omega))⟩
  have many : 2 ≤ (available F c n).card := by
    have := lo_le a
    have := le_hi b
    exact card_ge_two.mpr (by omega)
  obtain ⟨regular,large⟩ := ReducedPairs.common_grid w.good w.inside w.point big many
  have := regular.line.sep a b (by omega)
  omega

end Conjectures.Erdos272.Middle.ADSegment
