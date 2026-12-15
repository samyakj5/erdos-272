module

public import LeanNext.FixedBridgeCross

/-!
The point and repetition slots excluded against their doubled steps.
The common board has at most 299 positions. The three stripe lower
bounds 21, 26, 31 exclude one occurrence at each step, two at the
lower step, and two at the higher step, respectively.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridgeCross
open Finset CloseRows ShortBound
open scoped BigOperators Classical
noncomputable section

variable {n d : ℕ} {A G : Family} {X Y R : Block} {a z : ℤ}

def first (n d : ℕ) (G : Family) :=
  (board n).filter fun z => ∃ X ∈ atStep G 1 d, z ∈ fringe X

def second (n d : ℕ) (G : Family) :=
  (board n).filter fun z => ∃ r, 2 ≤ (fans (column (atStep G 1 d) d r) z).card

def compatible (G : Family) (d : ℕ) (z : ℤ) : Prop :=
  ∀ X ∈ atStep G 1 d, z ∈ fringe X →
    ∀ Y ∈ atStep G 1 (2*d), z ∈ fringe Y →
      SevenBridge.res d X = SevenBridge.res d Y

private theorem column_of (ok : compatible G d z)
    (hx : X ∈ atStep G 1 d) (zx : z ∈ fringe X)
    (hy : Y ∈ atStep G 1 (2*d)) (zy : z ∈ fringe Y) :
    X ∈ column (atStep G 1 d) d (lo (core Y)) :=
  mem_column.mpr ⟨hx,Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (ok X hx zx Y hy zy))⟩

private theorem both (hz : z ∈ second n d G) :
    ∃ X ∈ atStep G 1 d, z ∈ fringe X ∧
      ∃ Y ∈ column (atStep G 1 d) d (lo (core X)), z ∈ fringe Y ∧ X ≠ Y := by
  obtain ⟨_,r,big⟩ := mem_filter.mp hz
  obtain ⟨X,hx,Y,hy,diff⟩ := one_lt_card.mp big
  obtain ⟨cx,zx⟩ := mem_filter.mp hx
  obtain ⟨cy,zy⟩ := mem_filter.mp hy
  obtain ⟨sx,dx⟩ := mem_column.mp cx
  obtain ⟨sy,dy⟩ := mem_column.mp cy
  exact ⟨X,sx,zx,Y,mem_column.mpr ⟨sy,two_divides dx dy⟩,zy,diff⟩

private theorem two (u : X ⊆ R) (v : Y ⊆ R) :
    X.card + Y.card ≤ R.card + (X ∩ Y).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset u v)) _

private theorem three {P Q T : Block} (p : P ⊆ R) (q : Q ⊆ R) (t : T ⊆ R)
    (one : (P ∩ T).card ≤ 1) (other : (Q ∩ T).card ≤ 1) :
    (P ∪ Q).card + T.card ≤ R.card + 2 := by
  have ub : ((P ∪ Q) ∩ T).card ≤ 2 := by
    have eq : ((P ∪ Q) ∩ T) = ((P ∩ T) ∪ (Q ∩ T)) := by
      ext x
      simp only [mem_inter,mem_union]
      tauto
    rw [eq]
    exact (card_union_le ..).trans (Nat.add_le_add one other)
  exact (two (union_subset p q) t).trans (Nat.add_le_add_left ub _)

theorem no_single (l : Data n 16 A G a) (hu : n ≤ 299) (step : 8 ≤ d)
    (lower : z ∈ first n d G) (upper : z ∈ first n (2*d) G) :
    ¬ compatible G d z := by
  intro ok
  have hd : 0 < d := by omega
  have h := l.make (by decide : 3*1+2 ≤ 16) hd
  have g := l.make (by decide : 3*1+2 ≤ 16) (by omega : 0 < 2*d)
  obtain ⟨_,X,hx,zx⟩ := mem_filter.mp lower
  obtain ⟨_,Y,hy,zy⟩ := mem_filter.mp upper
  let R := stripe n (2*d) (lo (core Y))
  have sub : core Y ⊆ R := g.in_stripe (mem_column.mpr ⟨hy,by simp⟩)
  have size := two (show core X ∩ R ⊆ R from inter_subset_right) sub
  have bound : 7 ≤ (core X ∩ R).card := half_stripe h (column_of ok hx zx hy zy)
  have small : ((core X ∩ R) ∩ core Y).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans
      (across_count l hd hx hy zx zy)
  have Ysize := core_size g hy
  have total : 21 ≤ R.card := by omega
  have := (Nat.mul_le_mul_right (2*d) total).trans (stripe_bound n g.step_pos _)
  omega

theorem no_low (l : Data n 16 A G a) (hu : n ≤ 299) (step : 6 ≤ d)
    (lower : z ∈ second n d G) (upper : z ∈ first n (2*d) G) :
    ¬ compatible G d z := by
  intro ok
  have hd : 0 < d := by omega
  have h := l.make (by decide : 3*1+2 ≤ 16) hd
  have g := l.make (by decide : 3*1+2 ≤ 16) (by omega : 0 < 2*d)
  obtain ⟨X,hx,zx,W,cw,zw,diff⟩ := both lower
  have hw := (mem_column.mp cw).1
  obtain ⟨_,Y,hy,zy⟩ := mem_filter.mp upper
  let R := stripe n (2*d) (lo (core Y))
  have sub : core Y ⊆ R := g.in_stripe (mem_column.mpr ⟨hy,by simp⟩)
  have one : ((core X ∩ R) ∩ core Y).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans
      (across_count l hd hx hy zx zy)
  have other : ((core W ∩ R) ∩ core Y).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans
      (across_count l hd hw hy zw zy)
  have size := three inter_subset_right inter_subset_right sub one other
  have total : 26 ≤ R.card := by
    have left : 7 ≤ (core X ∩ R).card := half_stripe h (column_of ok hx zx hy zy)
    have right : 7 ≤ (core W ∩ R).card := half_stripe h (column_of ok hw zw hy zy)
    have overlap : ((core X ∩ R) ∩ (core W ∩ R)).card ≤ 1 :=
      parallel h hx hw diff zx zw (lo (core Y))
    have union := card_union_add_card_inter (core X ∩ R) (core W ∩ R)
    have base := core_size g hy
    omega
  have := (Nat.mul_le_mul_right (2*d) total).trans (stripe_bound n g.step_pos _)
  omega

theorem no_high (l : Data n 16 A G a) (hu : n ≤ 299) (step : 5 ≤ d)
    (lower : z ∈ first n d G) (upper : z ∈ second n (2*d) G) :
    ¬ compatible G d z := by
  intro ok
  have hd : 0 < d := by omega
  have h := l.make (by decide : 3*1+2 ≤ 16) hd
  have g := l.make (by decide : 3*1+2 ≤ 16) (by omega : 0 < 2*d)
  obtain ⟨_,X,hx,zx⟩ := mem_filter.mp lower
  obtain ⟨Y,hy,zy,W,cw,zw,diff⟩ := both upper
  have hw := (mem_column.mp cw).1
  let R := stripe n (2*d) (lo (core Y))
  have sub : core Y ⊆ R := g.in_stripe (mem_column.mpr ⟨hy,by simp⟩)
  have one : (core Y ∩ (core X ∩ R)).card ≤ 1 := by
    rw [inter_comm]
    exact (card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans
      (across_count l hd hx hy zx zy)
  have other : (core W ∩ (core X ∩ R)).card ≤ 1 := by
    rw [inter_comm]
    exact (card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans
      (across_count l hd hx hw zx zw)
  have size := three sub (g.in_stripe cw) inter_subset_right one other
  have labels : ({Y,W} : Family) ⊆ fans ({Y,W} : Family) z := by
    intro U hu'
    refine mem_filter.mpr ⟨hu',?_⟩
    rcases mem_insert.mp hu' with rfl | hU
    · exact zy
    rw [mem_singleton.mp hU]
    exact zw
  have sum : 26 ≤ (core Y ∪ core W).card := by
    have include' : ({Y,W} : Family) ⊆ atStep G 1 (2*d) :=
      insert_subset hy (singleton_subset_iff.mpr hw)
    have pool (U : Block) (hU : U ∈ ({Y,W} : Family)) : core U ⊆ core Y ∪ core W := by
      rcases mem_insert.mp hU with rfl | hU'
      · exact subset_union_left
      rw [mem_singleton.mp hU']
      exact subset_union_right
    have big := card_le_card labels
    rw [card_pair diff] at big
    exact (Nat.mul_le_mul_right _ big).trans (g.fan pool include' z)
  have total : 31 ≤ R.card := by
    have left : 7 ≤ (core X ∩ R).card := half_stripe h (column_of ok hx zx hy zy)
    omega
  have := (Nat.mul_le_mul_right (2*d) total).trans (stripe_bound n g.step_pos _)
  omega

end
end Conjectures.Erdos272.Middle.FixedBridgeCross
