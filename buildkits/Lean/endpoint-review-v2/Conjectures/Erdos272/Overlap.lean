module

public import Conjectures.Erdos272.Charge

/-! Lower bounds on the overlap with a shortest avoiding progression. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}

variable {l r m : ℕ} {P Q V : Pool} {u v : Pair}


theorem Scene.on_right (h : Scene F n t c p B) (hb : step B = 1) :
    (c:ℤ) < lo B := h.right_of h.member (by rw [hb]; simp)

theorem Frame.last (h : Frame A c p d l m r) :
    (p:ℤ) + ((r-m:ℕ):ℤ)*d ≤ pix c d r := by
  rw [Nat.cast_sub h.order]
  have hp := h.pivot
  unfold pix at hp ⊢
  linarith

theorem Scene.interval_overlap (h : Scene F n t c p B) (hb : step B = 1)
    (hg : Frame A c p d l m r) (hd : 0 < d) :
    min ((r-m)*d) (extent B) / d ≤ (overlap c d l r B).card := by
  have h1 := h.on_right hb
  have h2 := (h.pivot h.reg).1
  have h3 := h.line.span
  rw [hb,Nat.cast_one,mul_one] at h3
  have h4 := hg.last
  let v := min ((r-m)*d) (extent B)
  have h5 : (v:ℤ) ≤ ((r-m:ℕ):ℤ)*d := by exact_mod_cast min_le_left _ _
  have h6 : (v:ℤ) ≤ extent B := by exact_mod_cast min_le_right _ _
  let j := (lo B-(c:ℤ)-1)/d+1
  have hj : lo B ≤ pix c d j ∧ pix c d j < lo B + d := by
    have hh := Int.emod_add_mul_ediv (lo B-(c:ℤ)-1) d
    have hl := Int.emod_nonneg (lo B-(c:ℤ)-1) (by omega : (d:ℤ) ≠ 0)
    have hu := Int.emod_lt_of_pos (lo B-(c:ℤ)-1) (by omega : (0:ℤ) < d)
    dsimp [pix,j]
    rw [mul_add,mul_one]
    omega
  change v/d ≤ _
  rw [← card_range (v/d)]
  apply count_inj (fun i : ℕ => j+(i:ℤ))
  · intro i hi
    have hi' := (Nat.le_div_iff_mul_le hd).mp (Nat.succ_le_of_lt (mem_range.mp hi))
    have hi'' : ((i:ℤ)+1)*d ≤ v := by exact_mod_cast hi'
    have he : lo B ≤ pix c d (j+i) ∧ pix c d (j+i) ≤ lo B + v := by
      have hv : (0:ℤ) ≤ (d:ℤ)*i := by positivity
      unfold pix at hj ⊢
      constructor <;> linarith
    have ha : (0:ℤ) < j+i := (pix_lt (c := (c:ℤ)) hd).mp (by rw [pix_zero]; omega)
    have hu : j+i ≤ (r:ℤ) := (pix_le (c := (c:ℤ)) hd).mp (by omega)
    refine mem_overlap.mpr ⟨mem_marks.mpr (by omega),?_⟩
    exact (h.line.mem_iff (lo_mem h.line.ne)).mpr ⟨he.1,by omega,by rw [hb]; simp⟩
  · intro i _ j _ he
    exact Int.ofNat_inj.mp (add_left_cancel he)

theorem sparse_segment (hp : Line B d) (hd : 2 ≤ d) (hs : S ⊆ B)
    (hx : x ≤ y+1) (hi : ∀ z ∈ S, x ≤ z ∧ z ≤ y) :
    2*(S.card:ℤ) ≤ y-x+2 := by
  by_cases h : S.Nonempty
  · obtain ⟨z,hz⟩ := h
    have he := hi z hz
    have hh := residue_width hp.pos (fun _ hu _ hv => hp.divides (hs hu) (hs hv))
      hi (by omega)
    have hc := card_pos.mpr (show S.Nonempty from ⟨_,hz⟩)
    have hj := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ d by omega)
      (show 0 ≤ (S.card:ℤ)-1 by omega)
    linarith
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  omega

theorem Scene.sparse_overlap (h : Scene F n t c p B) (hb : 2 ≤ step B)
    (hg : Frame A c p 1 l m r) (ha : Inside n A) :
    l+r+2*extent B ≤ n+2*(overlap c 1 l r B).card := by
  let a := (c:ℤ)-l
  let b := (c:ℤ)+r
  let X := B.filter fun z => z < a
  let Y := B.filter fun z => b < z
  let H := B.filter fun z => a ≤ z ∧ z ≤ b
  have ha' : 1 ≤ a ∧ b ≤ n := by
    have hx := hg.slice.bounds ha hg.grid
    simpa [pix,a,b,sub_eq_add_neg] using (And.intro hx.1 hx.2.1)
  have hh : H.card ≤ (overlap c 1 l r B).card := by
    apply count_inj (fun z : ℤ => z-c)
    · intro z hz
      obtain ⟨hz,hl,hr⟩ := mem_filter.mp hz
      have hn : z ≠ c := fun h' => (mem_avoids.mp h.ex).2 (h' ▸ hz)
      dsimp [a] at hl
      dsimp [b] at hr
      exact mem_overlap.mpr ⟨mem_marks.mpr (by omega),by simpa [pix]⟩
    exact fun _ _ _ _ he => sub_left_inj.mp he
  have hc : B.card ≤ X.card+Y.card+H.card := by
    apply le_trans _ (Nat.add_le_add_right (card_union_le X Y) _)
    apply count_union
    intro z hz
    by_cases ha : z < a
    · exact .inl (mem_union_left _ (mem_filter.mpr ⟨hz,ha⟩))
    by_cases hb : b < z
    · exact .inl (mem_union_right _ (mem_filter.mpr ⟨hz,hb⟩))
    exact .inr (mem_filter.mpr ⟨hz,by omega⟩)
  have hl := sparse_segment h.line hb (show X ⊆ B from filter_subset ..)
    (show (1:ℤ) ≤ a-1+1 by omega) (by
      intro z hz
      have := mem_board.mp (h.sub (mem_filter.mp hz).1)
      have hl := (mem_filter.mp hz).2
      omega)
  have hr := sparse_segment h.line hb (show Y ⊆ B from filter_subset ..)
    (show b+1 ≤ (n:ℤ)+1 by omega) (by
      intro z hz
      have := mem_board.mp (h.sub (mem_filter.mp hz).1)
      have hr := (mem_filter.mp hz).2
      omega)
  dsimp [a,b] at hl hr
  have := card_pos.mpr h.line.ne
  unfold extent
  omega

end
end Conjectures.Erdos272
