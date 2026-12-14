module

public import Conjectures.Erdos272.DescentLowerRows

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

theorem near_one (l : Data n h A G a) (hh : 5 ≤ h) (hl : n+6 < 2*h)
    (hu : h ≤ n) : (near G 1).card ≤ 2*(n-h+1) := by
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
  let Z : Block := Icc 1 ((n:ℤ)-h+1) ∪ Icc (h:ℤ) n
  have hZ : Z.card ≤ 2*(n-h+1) := by
    apply (card_union_le ..).trans
    rw [Int.card_Icc,Int.card_Icc]
    omega
  have hz (S : Block) (hs : S ∈ near G 1) : fringe S ⊆ Z := by
    intro x hx'
    obtain ⟨hs',he⟩ := mem_sdiff.mp hx'
    have hx0 := mem_board.mp (hb.inside hs hs')
    obtain ⟨hc,hsz⟩ := coreLine S hs
    have hw := hc.width
    simp only [Nat.cast_one,mul_one] at hw
    have hlim := hc.bounds ((core_sub S).trans (hb.inside hs))
    rw [hc.interval,mem_Icc] at he
    simp only [Z,mem_union,mem_Icc]
    omega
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

