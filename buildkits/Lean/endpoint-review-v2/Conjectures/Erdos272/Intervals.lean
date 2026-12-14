module

public import Conjectures.Erdos272.Columns

/-! Sharper counts for step one and counts of progression members missing the centre. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}


def intervals (F : Family) (c : ℕ) := byStep (avoidingAP F c) 1

theorem mem_avoidingAP : S ∈ avoidingAP F c ↔ S ∈ regular F ∧ (c:ℤ) ∉ S :=
  mem_avoids

theorem mem_avoid_step : S ∈ byStep (avoidingAP F c) d ↔ S ∈ beam F d ∧ (c:ℤ) ∉ S := by
  simp only [mem_beam,mem_byStep,mem_avoidingAP]; tauto

theorem beam_split (F : Family) (c d : ℕ) :
    (beam F d).card = (byStep (rootedAP F c) d).card + (byStep (avoidingAP F c) d).card := by
  have h1 : through (beam F d) c = byStep (rootedAP F c) d := by
    ext; simp only [mem_through,rootedAP,mem_byStep,mem_beam]; tauto
  have h2 : avoids (beam F d) c = byStep (avoidingAP F c) d := by
    ext; simp only [mem_avoids,mem_avoid_step]
  exact (split_through (beam F d) c).symm.trans (by rw [h1,h2])

theorem Scene.avoid_cost (h : Scene F n t c p B) (hd : 0 < d) :
    ((byStep (avoidingAP F c) d).card:ℚ) ≤ slant n (extent B) d + 3*roundErr n d := by
  by_cases hv : (byStep (avoidingAP F c) d).Nonempty
  · obtain ⟨S,hs⟩ := hv
    have hu := h.box_upper (A := byStep (avoidingAP F c) d) (d := d) (l := 0)
      (fun _ hm => (mem_avoid_step.mp hm).1) (fun T hm => by
        have ht := (mem_avoidingAP.mp (mem_byStep.mp hm).1).1
        have hd := (mem_regular.mp ht).2.1.line
        have := (hd.bounds (h.inside (regular_sub _ ht))).1
        omega) (fun _ hm => (mem_avoid_step.mp hm).2)
    rw [Nat.sub_zero] at hu
    exact (Nat.cast_le.mpr hu).trans (h.full_corners hd
      ((Nat.le_div_iff_mul_le hd).mpr (h.avoiding_len hs).le))
  rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero]
  exact add_nonneg (slant_nonneg ..) (by positivity)

theorem Scene.interval_right (h : Scene F n t c p B) (hs : S ∈ intervals F c) :
    (c:ℤ) < lo S := by
  obtain ⟨hs',he⟩ := mem_byStep.mp hs
  exact h.right_of hs' (by simp only [he,Nat.cast_one,one_dvd])

theorem Scene.interval_eq (h : Scene F n t c p B) : intervals F c = rightCol F c 1 := by
  apply Subset.antisymm _ (right_sub ..)
  exact fun _ hs => mem_rightCol.mpr ⟨(mem_avoid_step.mp hs).1,h.interval_right hs⟩

theorem Scene.interval_weight (h : Scene F n t c p B) :
    ((intervals F c).card:ℚ) ≤ (1-lam c p)*cap n (extent B) + 4*(n+1) := by
  have hr := h.right_at Nat.one_pos
  rw [← h.interval_eq,Nat.div_one,Nat.div_one,roundErr,Nat.div_one,Nat.cast_add,Nat.cast_one] at hr
  have hb : extent B ≤ p+(n-p) := by rw [Nat.add_sub_of_le h.top]; exact h.width.le
  have hh := mul_le_mul_of_nonneg_left (corner_cap hb) (sub_nonneg.mpr h.weight.2.1)
  rw [Nat.cast_sub h.top,add_sub_cancel] at hh
  linarith only [hr,hh,mul_nonneg h.weight.1 (show (0:ℚ) ≤ n+1 by positivity)]

theorem Scene.interval_box (h : Scene F n t c p B) :
    (intervals F c).card ≤ (corner (p-c) (n-p) (extent B)).card := by
  have hu := h.box_upper (A := intervals F c) (d := 1) (l := c)
    (fun _ hs => (mem_avoid_step.mp hs).1) (fun _ hs => (h.interval_right hs).le)
    (fun _ hs => (mem_avoid_step.mp hs).2)
  rwa [Nat.div_one,Nat.div_one] at hu

theorem Scene.interval_cap (h : Scene F n t c p B) (hc : (c:ℤ) < lo B) :
    ((intervals F c).card:ℚ) ≤ cap ((n:ℚ)-c) (extent B) + 3*(n+1) := by
  have hb : extent B ≤ p-c+(n-p) := by
    have := h.room hc
    have := Nat.le_mul_of_pos_right (extent B) h.line.pos
    have := h.top
    have := h.cut
    omega
  have hh := corner_cap hb
  have he : ((p-c:ℕ):ℚ)+((n-p:ℕ):ℚ) = (n:ℚ)-c := by
    rw [Nat.cast_sub h.cut,Nat.cast_sub h.top]; ring
  rw [he] at hh
  exact (Nat.cast_le.mpr h.interval_box).trans
    (hh.trans (by linarith only [Nat.cast_nonneg (α:=ℚ) c]))

theorem Scene.interval_cut (h : Scene F n t c p B) (hc : (c:ℤ) < lo B)
    (hr : (extent B:ℚ) ≤ (n:ℚ)-p) :
    ((intervals F c).card:ℚ) ≤ tri ((n:ℚ)-c) (extent B) - ((n:ℚ)-p-extent B)^2/2 + 3*(n+1) := by
  have hb : extent B ≤ p-c+(n-p) := by
    have := h.room hc
    have := Nat.le_mul_of_pos_right (extent B) h.line.pos
    have := h.top
    have := h.cut
    omega
  have hh := corner_above hb
  have he : ((p-c:ℕ):ℚ)+((n-p:ℕ):ℚ) = (n:ℚ)-c := by
    rw [Nat.cast_sub h.cut,Nat.cast_sub h.top]; ring
  rw [he,Nat.cast_sub h.top,max_eq_left (sub_nonneg.mpr hr)] at hh
  apply (Nat.cast_le.mpr h.interval_box).trans
  unfold tri
  linarith only [hh,sq_nonneg (max (((p-c:ℕ):ℚ)-extent B) 0),Nat.cast_nonneg (α:=ℚ) c]

end
end Conjectures.Erdos272
