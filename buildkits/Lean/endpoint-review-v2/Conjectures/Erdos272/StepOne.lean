module

public import Conjectures.Erdos272.Overlap

/-! All covered pairs meeting the avoider can be charged on the interval grid. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}

variable {l r m : ℕ} {P Q V : Pool} {u v : Pair}


theorem width_profit {a X Y W H Z : ℚ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hy : 0 ≤ Y) (hh : 0 ≤ H) (hw : H ≤ W) (_hz : 0 ≤ Z)
    (hx : X ≤ a*(W-Y)) (hxy : X+Y ≤ W)
    (ht : Y ≤ H ∨ W-2*H ≤ 2*Z) :
    X*Y ≤ area W H + a*Z^2 := by
  rcases ht with ht|ht
  · have he := area_mono ht hw
    have hh := mul_nonneg (sub_nonneg.mpr hxy) hy
    unfold area at *
    linarith only [he,hh,sq_nonneg Y,mul_nonneg ha (sq_nonneg Z)]
  have h1 : X*Y ≤ a*(W^2/4) := by
    linarith only [mul_le_mul_of_nonneg_right hx hy,mul_nonneg ha (sq_nonneg (W-2*Y))]
  have h2 : W^2/4 ≤ area W H + Z^2 := by
    by_cases h : W ≤ 2*H
    · have he := area_mono (show W/2 ≤ H by linarith) hw
      unfold area at *
      linarith only [he,sq_nonneg W,sq_nonneg Z]
    have he := pow_le_pow_left₀ (by linarith : 0 ≤ W-2*H) ht 2
    unfold area
    linarith only [he,sq_nonneg H]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 ha,
    mul_le_mul_of_nonneg_right ha' (area_nonneg hh hw)]

theorem Scene.unit_profit (h : Scene F n t c p B) (hg : Frame A c p 1 l m r)
    (ha : Inside n A) :
    (l:ℚ)*((r-m:ℕ):ℚ) ≤ area (l+r) (overlap c 1 l r B).card +
      lam c p*(gap n (extent B))^2 := by
  have hl : l ≤ c := by simpa using (hg.widths ha).1
  have hp : p ≤ c+m := by
    have hh := hg.pivot
    simp only [pix,Nat.cast_one,one_mul] at hh
    omega
  have hv : (l:ℚ) ≤ c := by exact_mod_cast hl
  have hw : (p:ℚ) ≤ (c:ℚ)+m := by exact_mod_cast hp
  have hr := h.weight
  have hx : (l:ℚ) ≤ lam c p * ((l:ℚ)+r-((r-m:ℕ):ℚ)) := by
    rw [Nat.cast_sub hg.order]
    have h1 := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hr.2.1)
    have h2 := mul_le_mul_of_nonneg_left hw hr.1
    linarith only [h1,h2,hr.2.2.1]
  have h0 : ((overlap c 1 l r B).card:ℚ) ≤ (l:ℚ)+r := by exact_mod_cast overlap_le c 1 l r B
  apply width_profit hr.1 hr.2.1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h0 (gap_nonneg ..) hx
  · rw [Nat.cast_sub hg.order]; linarith only [Nat.cast_nonneg (α:=ℚ) m]
  have hh : r-m ≤ (overlap c 1 l r B).card ∨
      l+r+2*extent B ≤ n+2*(overlap c 1 l r B).card := by
    rcases eq_or_lt_of_le (show 1 ≤ step B from h.line.pos) with he|ht
    · have hh := h.interval_overlap he.symm hg Nat.one_pos
      rw [Nat.div_one,mul_one,min_le_iff] at hh
      have hl := (hg.widths ha).2.2
      omega
    exact .inr (h.sparse_overlap ht hg ha)
  rcases hh with hh|hh
  · left; exact_mod_cast hh
  right
  have hu : (l:ℚ)+r+2*extent B ≤ (n:ℚ)+2*(overlap c 1 l r B).card := by exact_mod_cast hh
  unfold gap
  linarith only [hu, le_max_left ((n:ℚ)/2-extent B) 0]

theorem Scene.frame_pays (h : Scene F n t c p B) (hg : Frame A c p 1 l m r)
    (ha : A ⊆ rootedAP F c) :
    (A.card:ℚ) ≤ lam c p*(gap n (extent B))^2 + noise n + (used F c \ ban n c B).card := by
  have hb := h.inside.sub (ha.trans (rooted_sub ..))
  have h0 := hg.fill_all Nat.one_pos n B
  have h1 := h.unit_profit hg hb
  have h2 : ((covered A c \ ban n c B).card:ℚ) ≤ (used F c \ ban n c B).card :=
    Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff (covered_mono c ha) Subset.rfl))
  have h3 : (l:ℚ)+r ≤ n := by
    have hx := (hg.widths hb).2.2
    exact_mod_cast (show l+r ≤ n by omega)
  linarith only [h0,h1,h2,h3,h.size.err_single,Nat.cast_nonneg (α:=ℚ) n]

theorem Scene.root_frame (h : Scene F n t c p B) (ha : (byStep (rootedAP F c) d).Nonempty) :
    ∃ l m r, Frame (byStep (rootedAP F c) d) c p d l m r := by
  have hv : Slice (byStep (rootedAP F c) d) c d := by
    rw [rooted_eq]
    exact regular_slice (star_through ..) d
  exact hv.frame (fun _ hs => h.pivot (through_sub _ _ (byStep_sub _ _ hs))) ha

theorem noise_nonneg (n : ℕ) : 0 ≤ noise n := div_nonneg (sq_nonneg _) (by norm_num)

theorem Scene.unit_count (h : Scene F n t c p B) :
    ((byStep (rootedAP F c) 1).card:ℚ) ≤ lam c p*(gap n (extent B))^2 +
      noise n + (used F c \ ban n c B).card := by
  by_cases ha : (byStep (rootedAP F c) 1).Nonempty
  · obtain ⟨l,m,r,hg⟩ := h.root_frame ha
    exact h.frame_pays hg (byStep_sub ..)
  rw [not_nonempty_iff_eq_empty.mp ha,card_empty,Nat.cast_zero]
  exact add_nonneg (add_nonneg (mul_nonneg h.weight.1 (sq_nonneg _))
    (noise_nonneg _)) (Nat.cast_nonneg _)

theorem Scene.primary (h : Scene F n t c p B) :
    tri n (extent B) ≤ ((intervals F c).card:ℚ) + lam c p*(gap n (extent B))^2 +
      suffix (regular F) n 2 + 2*noise n := by
  linarith only [h.toRooted.single h.ex,h.split_first,h.unit_count]

end
end Conjectures.Erdos272
