module

public import Conjectures.Erdos272.Mirror

/-! The sharp nonstar bound as soon as the exceptions are all nearly full. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


theorem large_meet (hb : Inside n F) (hf : Good F) (hn : 40 ≤ n)
    (hs : S ∈ F) (ht : T ∈ F) (hne : S ≠ T)
    (hk : 39*n ≤ 40*S.card) (hl : 39*n ≤ 40*T.card) :
    Line (S ∩ T) 1 ∧ middleBand n (n/20) ⊆ S ∩ T := by
  have hu := card_le_card (union_subset (hb hs) (hb ht))
  rw [card_board] at hu
  have he := card_union_add_card_inter S T
  have hx : n ≤ (S ∩ T).card + n/20 := by omega
  obtain ⟨d,hd⟩ := hf hs ht hne
  have h1 := hd.bounds ((inter_subset_left (s₁ := S) (s₂ := T)).trans (hb hs))
  have hp := hd.pos
  have de : d = 1 := by
    by_contra hn'
    have := Nat.mul_le_mul_left ((S ∩ T).card-1) (show 2 ≤ d by omega)
    omega
  subst d
  refine ⟨hd,?_⟩
  intro x hm
  have hw := hd.width
  simp only [Nat.cast_one,mul_one] at hw
  rw [hd.interval,mem_Icc]
  rw [mem_middleBand] at hm
  omega

def Nearly (F : Family) (n : ℕ) (c : ℤ) : Prop :=
  ∀ ⦃B⦄, B ∈ avoids F c → 39*n ≤ 40*B.card

theorem Nearly.reverse (h : Nearly F n c) : Nearly (reflect n F) n (mirror n c) := by
  intro B hb
  rw [avoids_reverse,mem_reflect] at hb
  simpa using h hb

theorem Nearly.band (hne : Nearly F n c) (hb : Inside n F) (hf : Good F) (hn : 40 ≤ n)
    (hs : 2 ≤ (avoids F c).card) (ht : S ∈ avoids F c) :
    middleBand n (n/20) ⊆ S := by
  obtain ⟨T,hT,hne'⟩ := exists_mem_ne hs S
  exact (large_meet hb hf hn (avoids_sub _ _ ht) (avoids_sub _ _ hT) hne'.symm
    (hne ht) (hne hT)).2.trans inter_subset_left

theorem Nearly.left (hne : Nearly F n c) (hb : Inside n F) (hf : Good F) (hn : 40 ≤ n)
    (hs : 2 ≤ (avoids F c).card) (hc : c ∈ board n) (hl : c ≤ ((n/20 : ℕ):ℤ)) :
    F.card ≤ base n := by
  have hd : Dense F n (n/20) c := by
    refine ⟨⟨(mem_board.mp hc).1,hl,by omega⟩,hb,fun _ => hne.band hb hf hn hs,?_⟩
    intro S ht T hu hst
    exact (large_meet hb hf hn (avoids_sub _ _ ht) (avoids_sub _ _ hu) hst
      (hne ht) (hne hu)).1
  exact dense_bound hd hf (by omega)

/-- All members that miss the given point have at least 97.5% of the ground set.
There may be any positive number of them, and they need not be progressions. -/
theorem near_full (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hs : 1 ≤ (avoids F c).card) (hne : Nearly F n c) :
    F.card ≤ n.choose 2 + 1 := by
  by_cases he : (avoids F c).card ≤ 2
  · exact few_avoiders hf hb hc hs he
  obtain ⟨B,hB⟩ := card_pos.mp hs
  have hbb := mem_avoids.mp hB
  have hlt := card_lt_card (show B ⊂ board n from
    ⟨hb hbb.1,fun h => hbb.2 (h hc)⟩)
  rw [card_board] at hlt
  have hn : 40 ≤ n := by have := hne hB; omega
  by_cases hl : c ≤ ((n/20 : ℕ):ℤ)
  · exact hne.left hb hf hn (by omega) hc hl
  have hl' : mirror n c ≤ ((n/20 : ℕ):ℤ) := by
    by_contra hm
    exact hbb.2 (hne.band hb hf hn (by omega) hB (mem_middleBand.mpr (by
      unfold mirror at hm
      omega)))
  have hs' : 2 ≤ (avoids (reflect n F) (mirror n c)).card := by
    rw [avoids_reverse,reflect_card]
    omega
  have hh := hne.reverse.left hb.reverse (hf.reverse n) hn hs' (mirror_board.mpr hc) hl'
  rwa [reflect_card,base] at hh

end
end Conjectures.Erdos272
