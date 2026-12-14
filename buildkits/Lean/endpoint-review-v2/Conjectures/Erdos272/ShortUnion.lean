module

public import Conjectures.Erdos272.OakList

/-! Above half the board, a progression missing one label is consecutive.
    Its extra label lies at an end of the board and is private to that row
    among all such rows. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace WorstPoint
variable {n h b s : ℕ} {S T : Block} {G A : Family} {a : ℤ}

theorem short_union (l : Data n h A G a) (hh : 5 ≤ h) (hl : n+6 < 2*h)
    (_hu : h ≤ n) : (near G 1).card ≤ n-h+1 := by
  have hi : Inside n G := l.inside.sub subset_union_left
  have coreLine (S : Block) (hs : S ∈ near G 1) :
      Line (core S) 1 ∧ h-1 ≤ (core S).card := by
    obtain ⟨hg,hf⟩ := mem_filter.mp hs
    have he := l.big hg
    have hd := (core_longest (card_pos.mp (by omega : 0 < S.card))).ap.line
    have hb := (hd.bounds ((core_sub S).trans (hi hg))).2.2
    have hv := core_card S
    unfold f at hf
    have hz : step (core S) = 1 := by
      have hp := hd.pos
      by_contra h
      have := Nat.mul_le_mul_left ((core S).card - 1) (show 2 ≤ step (core S) by omega)
      omega
    rw [hz] at hd
    exact ⟨hd,by omega⟩
  have hx : atStep G 1 1 = near G 1 := by
    unfold atStep
    exact filter_true_of_mem (fun S hS => (coreLine S hS).1.step_eq
      (by have := (coreLine S hS).2; omega))
  have hb := l.make (s:=1) (d:=1) (by omega) (by decide)
  rw [hx] at hb
  rcases (near G 1).eq_empty_or_nonempty with he|⟨T,hT⟩
  · simp [he]
  let Z : Block := board n \ core T
  have hZ : Z.card ≤ n-h+1 := by
    unfold Z
    rw [card_sdiff_of_subset ((core_sub T).trans (hb.inside hT)),card_board]
    have := (coreLine T hT).2
    omega
  have hz (S : Block) (hs : S ∈ near G 1) : fringe S ⊆ Z := by
    intro x hx'
    refine mem_sdiff.mpr ⟨hb.inside hs (mem_sdiff.mp hx').1,?_⟩
    intro ht
    have hmeet : (short 1 S ∩ short 1 T).Nonempty := by
      have hu : short 1 S ∪ short 1 T ⊆ board n :=
        union_subset ((short_sub ..).trans ((core_sub S).trans (hb.inside hs)))
          ((short_sub ..).trans ((core_sub T).trans (hb.inside hT)))
      have he := card_le_card hu
      rw [card_board] at he
      have := card_union_add_card_inter (short 1 S) (short 1 T)
      have h1 := hb.cropped hs
      have h2 := hb.cropped hT
      unfold length at *
      exact card_pos.mp (by omega)
    obtain ⟨y,hy⟩ := hmeet
    obtain ⟨hys,hyt⟩ := mem_inter.mp hy
    have he := trim_disjoint hb.good hs hT (core_longest (hb.ne hs)) (hb.line hs)
      (hb.line hT) (Nat.lt_succ_self (f S)) hx' (core_sub T ht) (core_sub T) hys
      (shrink hyt (by have := hb.count hs;have := hb.positive hT;omega))
    exact (mem_sdiff.mp hx').2 (by rw [he];exact ht)
  have hg (z : ℤ) (_ : z ∈ Z) : (fans (near G 1) z).card ≤ 1 := by
    have he := hb.all_fan z
    by_contra! hm
    have := Nat.mul_le_mul_right (length h 1) (show 2 ≤ (fans (near G 1) z).card by omega)
    unfold length at *
    omega
  have hs' : (∑ _S ∈ near G 1, (1:ℕ)) ≤ ∑ S ∈ near G 1, (fringe S).card :=
    sum_le_sum (fun _ hS => hb.positive hS)
  rw [incidence_eq _ _ _ hz,sum_const,smul_eq_mul,mul_one] at hs'
  exact hs'.trans ((sum_le_sum hg).trans (by simpa using hZ))

end WorstPoint
end
end Conjectures.Erdos272


