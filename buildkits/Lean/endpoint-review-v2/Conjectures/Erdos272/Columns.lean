module

public import Conjectures.Erdos272.Endpoints

/-! The contribution of left and right endpoint columns on each grid. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}


def rect (n c p : ℕ) : ℚ := (c:ℚ)*(n-p)
def beam (F : Family) (d : ℕ) := byStep (regular F) d
def rightCol (F : Family) (c d : ℕ) := (beam F d).filter fun S => (c:ℤ) < lo S
def leftCol (F : Family) (c d : ℕ) := (beam F d).filter fun S => lo S ≤ c
def avoidingAP (F : Family) (c : ℕ) := avoids (regular F) c

@[simp] theorem mem_beam : S ∈ beam F d ↔ S ∈ regular F ∧ step S = d := mem_byStep
@[simp] theorem mem_rightCol : S ∈ rightCol F c d ↔ S ∈ beam F d ∧ (c:ℤ) < lo S := mem_filter
@[simp] theorem mem_leftCol : S ∈ leftCol F c d ↔ S ∈ beam F d ∧ lo S ≤ c := mem_filter

theorem Scene.rect_nonneg (h : Scene F n t c p B) : 0 ≤ rect n c p :=
  mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h.top))

theorem Scene.left_cost (h : Scene F n t c p B) (hd : 0 < d) :
    ((leftCol F c d).card:ℚ) ≤ rect n c p * wt d + 3*roundErr n d := by
  have hu := h.left_upper (A := leftCol F c d) (filter_subset ..)
    (fun S hs => (mem_leftCol.mp hs).2)
  have h1 : ((leftCol F c d).card:ℚ) ≤ (((c/d:ℕ):ℚ)+1)*((((n-p)/d:ℕ):ℚ)+1) := by
    exact_mod_cast hu
  have h2 := (div_floor c hd).1
  have h3 := (div_floor (n-p) hd).1
  rw [Nat.cast_sub h.top] at h3
  have h4 : ((c/d:ℕ):ℚ) ≤ ((n/d:ℕ):ℚ) := by exact_mod_cast
    (Nat.div_le_div_right (h.cut.trans h.top) : c/d ≤ n/d)
  have h5 : (((n-p)/d:ℕ):ℚ) ≤ ((n/d:ℕ):ℚ) := by exact_mod_cast
    (Nat.div_le_div_right (Nat.sub_le n p) : (n-p)/d ≤ n/d)
  have he := mul_le_mul h2 h3 (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hu' : (c:ℚ)/d*((n-p:ℚ)/d) = rect n c p * wt d := by
    unfold rect wt
    rw [div_mul_div_comm,sq]
    ring
  rw [hu'] at he
  unfold roundErr
  push_cast
  linarith only [h1,h4,h5,he,Nat.cast_nonneg (α:=ℚ) (n/d)]

theorem Scene.full_corners (h : Scene F n t c p B) (hd : 0 < d) (hsmall : extent B ≤ n/d) :
    ((corner (p/d) ((n-p)/d) (extent B)).card:ℚ) ≤
      slant n (extent B) d + 3*roundErr n d :=
  corner_slant hd (by
    apply Nat.div_add_div_le_add_div.trans
    rw [Nat.add_sub_of_le h.top]) hsmall

theorem Scene.right_at (h : Scene F n t c p B) (hd : 0 < d) :
    ((rightCol F c d).card:ℚ) ≤ (1-lam c p) * (corner (p/d) ((n-p)/d) (extent B)).card +
      roundErr n d := by
  have hu := h.box_upper (A := rightCol F c d) (l := c) (filter_subset ..)
    (fun _ hs => (mem_rightCol.mp hs).2.le)
    (fun _ hs he => (mem_rightCol.mp hs).2.not_ge (lo_le he))
  have h1 := corner_weight (sub_nonneg.mpr h.weight.2.1) (Nat.sub_le p c)
    h.weight.2.2.2 hd ((n-p)/d) (extent B)
  have h2 : ((((n-p)/d:ℕ):ℚ)+1) ≤ (roundErr n d:ℚ) := by
    unfold roundErr
    exact_mod_cast Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le n p))
  exact (Nat.cast_le.mpr hu).trans (h1.trans (add_le_add (le_refl _) h2))

theorem right_sub (F : Family) (c d : ℕ) : rightCol F c d ⊆ byStep (avoidingAP F c) d := by
  intro S hs
  obtain ⟨hs,hl⟩ := mem_rightCol.mp hs
  obtain ⟨hr,he⟩ := mem_beam.mp hs
  exact mem_byStep.mpr ⟨mem_avoids.mpr ⟨hr,fun hh => hl.not_ge (lo_le hh)⟩,he⟩

theorem Scene.avoiding_len (h : Scene F n t c p B) (hs : S ∈ byStep (avoidingAP F c) d) :
    extent B*d < n := by
  obtain ⟨hs,he⟩ := mem_byStep.mp hs
  have ht := (mem_avoids.mp hs).1
  have hl := (mem_regular.mp ht).2.1.line
  rw [← he]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (h.shortest hs))
    (hl.bounds (h.inside (regular_sub _ ht))).2.2

theorem slant_nonneg (n k d : ℕ) : 0 ≤ slant n k d :=
  div_nonneg (sq_nonneg _) (by norm_num)

theorem Scene.right_cost (h : Scene F n t c p B) (hd : 0 < d) :
    ((rightCol F c d).card:ℚ) ≤ (1-lam c p)*slant n (extent B) d + 4*roundErr n d := by
  have hx := sub_nonneg.mpr h.weight.2.1
  by_cases hu : (rightCol F c d).Nonempty
  · obtain ⟨S,hs⟩ := hu
    have ht := h.avoiding_len (right_sub _ _ _ hs)
    have hr := h.full_corners hd ((Nat.le_div_iff_mul_le hd).mpr ht.le)
    have hk := mul_le_mul_of_nonneg_left hr hx
    linarith only [hk,h.right_at hd,mul_nonneg h.weight.1 (Nat.cast_nonneg (α:=ℚ) (roundErr n d))]
  rw [not_nonempty_iff_eq_empty.mp hu,card_empty,Nat.cast_zero]
  exact add_nonneg (mul_nonneg hx (slant_nonneg ..)) (by positivity)

theorem Scene.beam_cost (h : Scene F n t c p B) (hd : 0 < d) :
    ((beam F d).card:ℚ) ≤ rect n c p * wt d +
      (1-lam c p)*slant n (extent B) d + 7*roundErr n d := by
  have h0 : (beam F d).card ≤ (leftCol F c d).card + (rightCol F c d).card := by
    apply count_union
    intro S hs
    exact (le_or_gt (lo S) (c:ℤ)).imp (fun h' => mem_leftCol.mpr ⟨hs,h'⟩)
      (fun h' => mem_rightCol.mpr ⟨hs,h'⟩)
  have he : ((beam F d).card:ℚ) ≤ (leftCol F c d).card + ((rightCol F c d).card:ℚ) := by
    exact_mod_cast h0
  linarith only [he,h.left_cost hd,h.right_cost hd]

end
end Conjectures.Erdos272
