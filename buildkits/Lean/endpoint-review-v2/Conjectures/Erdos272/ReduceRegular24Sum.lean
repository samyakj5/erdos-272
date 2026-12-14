module

public import Conjectures.Erdos272.ReduceRegular24Area

/-! The aggregate capacity after restricting every nonordinary step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace WorstPoint

variable {x y z a c u : ℤ} {d e k L M r v w n j i m : ℕ} {S T B Y : Block} {F G : Family}

def longProgressions (F : Family) (k d : ℕ) :=
  (byStep (regular F) d).filter fun S => k ≤ S.card

theorem step_capacity (w : Witness F n c B) (hk : 2 ≤ k) (hd : 0 < d) :
    4*(longProgressions F k d).card ≤ capacity k ((n-1)/d) := by
  have hn : 0 < n := by have := mem_board.mp w.point; omega
  let V := longProgressions F k d
  by_cases he : V.Nonempty
  case neg =>
    change 4*V.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp he]
  have hs : V ⊆ byStep (regular F) d := filter_subset ..
  obtain ⟨a,ha⟩ := byStep_anchor w.good Subset.rfl (he.mono hs)
  have hh : Slice V a d := ⟨fun _ hS => ha.line (hs hS),ha.star.sub hs,
    fun _ hS => ha.size (hs hS)⟩
  have hb : Inside ((n-1)+1) V := by
    rw [Nat.sub_add_cancel hn]
    exact w.inside.sub (hs.trans (step_sub Subset.rfl d))
  exact pivot_length hh hb hd (by omega) (fun _ hS => (mem_filter.mp hS).2)

theorem regular_split (w : Witness F n c B) (hk : 2 ≤ k) :
    (regular F).card ≤ (ordinary F).card + (smallProgressions F k).card +
      ∑ d ∈ Icc 2 ((n-1)/(k-1)), (longProgressions F k d).card := by
  let V := (regular F).filter fun S => k ≤ S.card ∧ 2 ≤ step S
  have hs : (regular F).card ≤ (ordinary F ∪ smallProgressions F k).card + V.card := by
    apply count_union
    intro S hS
    have hp := (mem_regular.mp hS).2.1.line.pos
    by_cases he : step S = 1
    · exact .inl (mem_union_left _ (mem_byStep.mpr ⟨hS,he⟩))
    rcases lt_or_ge S.card k with hl|hl
    · exact .inl (mem_union_right _ (mem_filter.mpr ⟨hS,hl⟩))
    exact .inr (mem_filter.mpr ⟨hS,hl,by omega⟩)
  refine hs.trans (Nat.add_le_add (card_union_le ..) (count_cover _ ?_))
  intro S hS
  obtain ⟨hS,hl,hp⟩ := mem_filter.mp hS
  have ht := ((mem_regular.mp hS).2.1.line.bounds (w.inside (regular_sub _ hS))).2.2
  have hv : step S ≤ (n-1)/(k-1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr
    rw [Nat.mul_comm]
    have := Nat.mul_le_mul_right (step S) (Nat.sub_le_sub_right hl 1)
    omega
  exact ⟨step S,mem_Icc.mpr ⟨hp,hv⟩,mem_filter.mpr ⟨mem_byStep.mpr ⟨hS,rfl⟩,hl⟩⟩

def capSum (m k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => capSum m k j + capacity k (m/(j+2))

def regularCap (n k : ℕ) :=
  (n+1)^2 + 4*k.choose 3 + capSum (n-1) k ((n-1)/(k-1)-1)

theorem cap_eq (m k j : ℕ) :
    capSum m k (j-1) = ∑ d ∈ Icc 2 j, capacity k (m/d) := by
  induction j with
  | zero => simp [capSum]
  | succ j ih =>
    by_cases h : j = 0
    · subst j
      simp [capSum]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [Nat.succ_sub_one,capSum,sum_Icc_succ_top (by omega)]
    rw [Nat.succ_sub_one] at ih
    rw [ih]

theorem Second.regular_cap (w : Witness F n c B) (r : Second F c u Y)
    (ht : 2 ≤ k) (hh : k ≤ Y.card) (hk : Y.card ≤ B.card) :
    4*(regular F).card + Holes.deficit n (ordinary F) ≤ regularCap n k := by
  obtain ⟨a,ha⟩ := w.data
  have hc := ha.atlas.eq
  have hs := regular_split w ht
  have hv := r.short_regular w hh hk
  have ht := sum_le_sum (s:=Icc 2 ((n-1)/(k-1)))
    (fun d hd => step_capacity w ht (show 0 < d by have := (mem_Icc.mp hd).1; omega))
  rw [← mul_sum,← cap_eq] at ht
  unfold regularCap
  omega


end WorstPoint


end
end Conjectures.Erdos272
