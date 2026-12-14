module

public import Conjectures.Erdos272.Clash

/-! The two extremal functions, for every sufficiently large board. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}


theorem Rooted.nonstar_bound (h : Rooted F n t x) (hne : ¬ Star F x) :
    F.card ≤ base n := by
  have hs : 1 ≤ (avoids F x).card := by
    by_contra! hh
    apply hne
    intro S hm
    by_contra hx
    exact hh.not_ge (card_pos.mpr ⟨S,mem_avoids.mpr ⟨hm,hx⟩⟩)
  by_cases ha : (avoids (regular F) x).Nonempty
  · obtain ⟨y,hy,hp⟩ := h.pivot (ha.mono (avoids_sub ..))
    rcases le_total x y with he|he
    · obtain ⟨B,hb⟩ := scene_exists h hy hp he ha
      exact hb.bound
    have ha' : (avoids (regular (reflect n F)) (mirror n x)).Nonempty := by
      rw [regular_reflect,avoids_reverse]
      exact ha.image _
    obtain ⟨B,hb⟩ := scene_exists h.reverse (mirror_board.mpr hy) (hp.reverse n)
      (by unfold mirror; omega) ha'
    simpa only [reflect_card] using hb.bound
  apply h.finish hs
  rw [not_nonempty_iff_eq_empty.mp ha]
  simp only [card_empty,Nat.cast_zero,mul_zero]
  exact sq_nonneg _

theorem nonstar_bound (hn : Size n t) (hf : Good F) (hb : Inside n F)
    (hs : ¬ ∃ x, Star F x) : F.card ≤ base n := by
  rcases le_total F.card (base n) with h|h
  · exact h
  obtain ⟨x,hx⟩ := LargeFamily.root (F:=F) (n:=n) (t:=t) ⟨hb,hf,hn,h⟩
  exact hx.nonstar_bound fun hh => hs ⟨x,hh⟩

theorem unrestricted_bound (hn : Size n t) (hf : Good F) (hb : Inside n F) :
    F.card ≤ szabo n := by
  by_cases h : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := h
    exact sharp_star_bound hf hb hx
  exact (nonstar_bound hn hf hb h).trans (Nat.le_add_right _ _)

/-- With no point common to all members, the sharp answer drops to choose(n,2)+1. -/
theorem nonstar_exact_of_size (hn : Size n t) :
    IsGreatest {k : ℕ | ∃ F, Inside n F ∧ Good F ∧ (¬ ∃ x, Star F x) ∧ F.card = k}
      (n.choose 2 + 1) := by
  have h := hn.huge
  have hm := middle_mem (n:=n) (by omega)
  refine ⟨⟨_,antiStar_inside hm,antiStar_good hm,?_,antiStar_card hm⟩,?_⟩
  · rintro ⟨x,hx⟩
    exact antiStar_no_center hm (by omega) x hx
  rintro k ⟨F,hb,hf,hs,rfl⟩
  exact nonstar_bound hn hf hb hs

theorem exact_of_size (hn : Size n t) :
    IsGreatest {k : ℕ | ∃ F, Inside n F ∧ Good F ∧ F.card = k}
      (n.choose 2 + (n+3)/4) := by
  have h := hn.huge
  refine ⟨szabo_lower (by omega),?_⟩
  rintro k ⟨F,hb,hf,rfl⟩
  exact (unrestricted_bound hn hf hb).trans_eq (szabo_eq (by omega))

/-- Every family larger than the sharp nonstar bound has a common element. -/
theorem eventual_common :
    ∃ N : ℕ, ∀ n ≥ N, ∀ F, Inside n F → Good F → n.choose 2 + 1 < F.card →
      ∃ x, Star F x := by
  obtain ⟨N,hN⟩ := size_eventual
  refine ⟨N,?_⟩
  intro n hn F hb hf h
  obtain ⟨t,ht⟩ := hN n hn
  by_contra hs
  exact h.not_ge (nonstar_bound ht hf hb hs)

theorem eventual_nonstar_exact :
    ∃ N : ℕ, ∀ n ≥ N, IsGreatest
      {k : ℕ | ∃ F, Inside n F ∧ Good F ∧ (¬ ∃ x, Star F x) ∧ F.card = k}
      (n.choose 2 + 1) := by
  obtain ⟨N,hN⟩ := size_eventual
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨t,ht⟩ := hN n hn
  exact nonstar_exact_of_size ht

/-- Erdős 272 for all sufficiently large n. There is no common-point hypothesis. -/
theorem eventual_exact :
    ∃ N : ℕ, ∀ n ≥ N, IsGreatest {k : ℕ | ∃ F, Inside n F ∧ Good F ∧ F.card = k}
      (n.choose 2 + (n+3)/4) := by
  obtain ⟨N,hN⟩ := size_eventual
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨t,ht⟩ := hN n hn
  exact exact_of_size ht

end
end Conjectures.Erdos272
