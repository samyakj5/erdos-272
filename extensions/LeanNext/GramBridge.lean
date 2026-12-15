module

public import LeanNext.LargeHeightRate

/-!
A denominator improvement for short cores. With three labels on a
seventeen-element row, any ten-term progression outside a longest
progression has twice its step and uses all three labels. There is
at most one such progression. Its layer raises the private-triple
bound from 132 to 144 without requiring a bound on the board.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramBridge
open Finset TriplePrice
open GapCount (A)
open TotientTail (grids mem_grids)
open scoped BigOperators Classical
noncomputable section

variable {X P Q R : Block} {a j k m v : ℕ}

/-- If a layer has any grid, its length itself is a lower bound on
the longest progression. This includes the boundary 2m = 3j+1. -/
theorem deficit (hp : Longest X P) (half : X.card < 2*j) (lt : j < X.card)
    (dense : 2*X.card ≤ 3*j+1 ∨ 2*X.card ≤ 2*j+P.card) :
    min (X.card-P.card) (X.card-j) ≤ A X.card j - (grids X j).card := by
  by_cases ne : (grids X j).Nonempty
  · obtain ⟨Q,hq⟩ := ne
    obtain ⟨sub,size,ap⟩ := mem_grids.mp hq
    have big := hp.longest sub ap
    exact LargeHeight.deficit hp half lt (.inr (by omega))
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.sub_zero,LargeHeight.one_step lt.le half]
  exact min_le_right _ _

private theorem doubled (hp : Longest X P) (low : 12 ≤ P.card) (high : P.card ≤ 14)
    (space : 2*X.card ≤ P.card+20)
    (hq : Q ∈ grids X 9) (outside : Q ∉ grids P 9) :
    step Q = 2*step P ∧ P ∪ Q = X := by
  obtain ⟨sub,size,ap⟩ := mem_grids.mp hq
  have room := card_le_card (union_subset hp.sub sub)
  have both := card_union_add_card_inter P Q
  have ne : (P ∩ Q).Nonempty := card_pos.mp (by omega)
  have line := (hp.ap.inter ap ne).line
  have eq := Twelve.step_of_dense ap.line line inter_subset_right (by omega)
  have diff : step Q ≠ step P := by
    intro e
    have same := ap.line
    rw [e] at same
    obtain ⟨x,hx⟩ := ne
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    exact outside (mem_grids.mpr ⟨hp.no_extend hp.ap.line same sub h1 h2,size,ap⟩)
  have bound : 2*(P ∩ Q).card ≤ P.card+1 := by
    by_contra! big
    exact diff (eq.symm.trans (Twelve.step_of_dense hp.ap.line line inter_subset_left big))
  have un : P ∪ Q = X := eq_of_subset_of_card_le (union_subset hp.sub sub) (by omega)
  refine ⟨?_,un⟩
  have width := hp.ap.line.width_ge ((inter_subset_left : P ∩ Q ⊆ P) (lo_mem ne))
    ((inter_subset_left : P ∩ Q ⊆ P) (hi_mem ne))
  rw [line.width,eq] at width
  have pos := hp.ap.line.pos
  have less : step Q < 3*step P := by
    by_contra! big
    have p := mul_le_mul_of_nonneg_left (show (3:ℤ)*step P ≤ step Q by omega)
      (show (0:ℤ) ≤ ((P ∩ Q).card:ℤ)-1 by omega)
    have q := mul_lt_mul_of_pos_right
      (show (P.card:ℤ)-1 < 3*(((P ∩ Q).card:ℤ)-1) by omega)
      (show (0:ℤ) < step P by omega)
    linarith only [p,q,width]
  obtain ⟨t,ht⟩ := hp.ap.line.dvd_of_subset line inter_subset_left (by omega)
  rw [eq] at ht
  have qt := ap.line.pos
  have upper : t < 3 := by
    by_contra! big
    have := Nat.mul_le_mul_left (step P) big
    omega
  have two : t = 2 := by
    by_contra h
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · rw [Nat.mul_zero] at ht
      omega
    rw [Nat.mul_one] at ht
    exact diff ht
  rw [ht,two,mul_comm]

private theorem ordered (hp : Longest X P) (high : P.card ≤ 14)
    (hq : Q ∈ grids X 9) (hr : R ∈ grids X 9)
    (sq : step Q = 2*step P) (sr : step R = 2*step P)
    (uq : P ∪ Q = X) (ur : P ∪ R = X) : lo R ≤ lo Q := by
  obtain ⟨subQ,sizeQ,apQ⟩ := mem_grids.mp hq
  obtain ⟨subR,sizeR,apR⟩ := mem_grids.mp hr
  have left := apQ.line.width
  have right := apR.line.width
  rw [sizeQ,sq] at left
  rw [sizeR,sr] at right
  norm_num at left right
  by_contra! lt
  have lx : lo Q ∈ P := by
    have h : lo Q ∈ P ∪ R := ur.symm ▸ subQ (lo_mem apQ.ne)
    exact (mem_union.mp h).resolve_right (fun h => lt.not_ge (lo_le h))
  have rx : hi R ∈ P := by
    have h : hi R ∈ P ∪ Q := uq.symm ▸ subR (hi_mem apR.ne)
    exact (mem_union.mp h).resolve_right (fun h => by have := le_hi h; omega)
  have pos := hp.ap.line.pos
  have wide := hp.ap.line.width_ge lx rx
  have small := mul_le_mul_of_nonneg_right
    (show (P.card:ℤ)-1 ≤ 13 by omega) (show (0:ℤ) ≤ step P by omega)
  omega

theorem nine (hp : Longest X P) (low : 12 ≤ P.card) (high : P.card ≤ 14)
    (space : 2*X.card ≤ P.card+20) :
    (grids X 9).card ≤ P.card-9+1 := by
  have small : (grids X 9 \ grids P 9).card ≤ 1 := by
    apply card_le_one.mpr
    intro Q hq R hr
    obtain ⟨hq,outQ⟩ := mem_sdiff.mp hq
    obtain ⟨hr,outR⟩ := mem_sdiff.mp hr
    obtain ⟨sq,uq⟩ := doubled hp low high space hq outQ
    obtain ⟨sr,ur⟩ := doubled hp low high space hr outR
    have le := ordered hp high hq hr sq sr uq ur
    have ge := ordered hp high hr hq sr sq ur uq
    have lq := (mem_grids.mp hq).2.2.line
    have lr := (mem_grids.mp hr).2.2.line
    rw [sq] at lq
    rw [sr] at lr
    have width := lq.width
    rw [(mem_grids.mp hq).2.1,← (mem_grids.mp hr).2.1,← lr.width] at width
    exact lq.ext lr (by omega) (by omega)
  have total := card_sdiff_add_card_inter (grids X 9) (grids P 9)
  have base := (card_le_card (inter_subset_right : grids X 9 ∩ grids P 9 ⊆ grids P 9)).trans
    (Denominator.count_le P 9 (by decide))
  rw [LargeHeight.one_step (by omega : 9 ≤ P.card) (by omega)] at base
  omega

private theorem cost (size : X.card = m) (lower : 2 ≤ a)
    (f : ℕ → ℕ) (price : v = ∑ j ∈ Ico a m, j.totient * f j)
    (localCost : ∀ j : ℕ, a ≤ j → j < m → f j ≤ A m j - (grids X j).card) :
    v ≤ (privateSet X).card := by
  rw [Denominator.private_eq,size,price]
  have sub : Ico a m ⊆ Ico 2 m := fun j hj =>
    mem_Ico.mpr ⟨lower.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  apply sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (localCost j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)

theorem seventeen (hp : Longest X P) (size : X.card = 17) (more : P.card+3 ≤ X.card) :
    144 ≤ (privateSet X).card := by
  by_cases three : X.card = P.card+3
  · refine cost size (by decide : 2 ≤ 9)
      (fun j => if j = 9 then 2 else min 3 (17-j)) (by decide) ?_
    intro j hj top
    split
    next eq =>
      subst j
      have miss := nine hp (by omega) (by omega) (by omega)
      rw [LargeHeight.one_step (by decide : 9 ≤ 17) (by decide)]
      omega
    have hit := deficit hp (j := j) (by omega) (by omega) (.inr (by omega))
    rw [size] at hit
    omega
  have more' : 146 ≤ (privateSet X).card := by
    refine cost size (by decide : 2 ≤ 11) (fun j => min 4 (17-j)) (by decide) ?_
    intro j hj top
    have hit := deficit hp (j := j) (by omega) (by omega) (.inl (by omega))
    rw [size] at hit
    omega
  omega

end
end Conjectures.Erdos272.Middle.GramBridge
