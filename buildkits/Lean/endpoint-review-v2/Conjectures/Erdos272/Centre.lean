module

public import Conjectures.Erdos272.Regular

/-! The common point for all small members of a large family. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {t : ℕ}

structure LargeFamily (F : Family) (n t : ℕ) : Prop where
  inside : Inside n F
  good : Good F
  size : Size n t
  enough : base n ≤ F.card

structure Rooted (F : Family) (n t : ℕ) (c : ℤ) : Prop extends LargeFamily F n t where
  mem : c ∈ board n
  star : Star (smalls F t) c

theorem sq_base (n : ℕ) : n^2 + 2 = 2*base n + n := by
  have h := pairs_card (board n)
  rw [card_pairs,card_board] at h
  rw [sq,base]
  omega

theorem LargeFamily.many (h : LargeFamily F n t) : 2 ≤ F.card := by
  have := h.size.huge
  have := h.enough
  have hs := sq_base n
  have hh : 3*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem LargeFamily.tiny_bound (h : LargeFamily F n t) :
    (tiny F).card ≤ 2*n := by
  by_cases he : (tiny F).Nonempty
  · obtain ⟨S,hs⟩ := he
    obtain ⟨hs,hs'⟩ := mem_tiny.mp hs
    apply le_trans _ (Nat.mul_le_mul_right _ hs')
    apply count_cover_le (fun c => tiny (through F c))
    · intro T ht
      obtain ⟨ht,ht'⟩ := mem_tiny.mp ht
      obtain ⟨x,hx,hy⟩ := h.good.hits hs ht (h.good.ne h.many hs)
      exact ⟨x,hx,mem_tiny.mpr ⟨mem_through.mpr ⟨ht,hy⟩,ht'⟩⟩
    intro c _
    apply (tiny_count h.good h.inside (through_sub F c) (star_through F c)).trans
    exact (card_filter_le ..).trans (le_of_eq (card_board _))
  simp [not_nonempty_iff_eq_empty.mp he]

theorem LargeFamily.breakdown (h : LargeFamily F n t) :
    F.card ≤ 2*n+(regular F).card+(heavy F t).card+(crooked (smalls F t)).card := by
  have h1 := split_regular F
  have h2 : (crooked F).card ≤ (heavy F t).card+(crooked (smalls F t)).card := by
    apply count_union
    intro S hs
    rcases lt_or_ge (t^40) S.card with k|k
    · exact .inl (mem_heavy.mpr ⟨hs,k⟩)
    exact .inr (mem_crooked.mpr ⟨mem_smalls.mpr ⟨(mem_crooked.mp hs).1,k⟩,
      (mem_crooked.mp hs).2⟩)
  have := h.tiny_bound
  omega

theorem Size.nt_bound (h : Size n t) : 10^40*(n*t^81) ≤ n^2 := by
  have hh := (h.gap (by decide : 81 < 100) (le_refl _)).trans h.lower
  rw [mul_left_comm,sq]
  exact Nat.mul_le_mul_left n hh

theorem Size.linear (h : Size n t) : n*t ≤ n*t^81 ∧ n ≤ n*t := by
  exact ⟨Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _),Nat.le_mul_of_pos_right _ h.pos⟩

theorem LargeFamily.heavy_small (h : LargeFamily F n t) :
    10^40*(heavy F t).card ≤ n^2 := by
  have hk := h.size.gap (by decide : 1 < 4) (by decide : 7 ≤ 10^40)
  rw [pow_one] at hk
  have hh := ((Nat.mul_le_mul_left 7 h.size.big).trans hk)
  have hl := (Nat.mul_le_mul_right _ hh).trans (heavy_count h.good h.inside h.size)
  rw [mul_assoc] at hl
  exact Nat.le_of_mul_le_mul_left hl (by decide)

theorem LargeFamily.root (h : LargeFamily F n t) :
    ∃ c, Rooted F n t c := by
  have hx : n*t^81 < (crooked (smalls F t)).card := by
    have h1 := h.breakdown
    have h2 := regular_bound h.good h.inside h.size
    have h3 := h.enough
    have h4 := sq_base n
    have h5 := h.heavy_small
    have h6 := h.size.linear
    have h7 := h.size.nt_bound
    rw [mul_assoc] at h2
    omega
  obtain ⟨c,hc,hs⟩ := small_centre h.good h.inside h.size h.many hx
  exact ⟨c,h,hc,hs⟩

theorem reflected_smalls (F : Family) (n t : ℕ) :
    smalls (reflect n F) t = reflect n (smalls F t) := by
  ext; simp

theorem Rooted.reverse (h : Rooted F n t c) :
    Rooted (reflect n F) n t (mirror n c) := by
  refine ⟨⟨h.inside.reverse,h.good.reverse n,h.size,by rw [reflect_card]; exact h.enough⟩,
    mirror_board.mpr h.mem,?_⟩
  rw [reflected_smalls]
  exact h.star.reverse n

end
end Conjectures.Erdos272
