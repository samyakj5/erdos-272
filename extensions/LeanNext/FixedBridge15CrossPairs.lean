module

public import LeanNext.FixedBridge15Cross
public import LeanNext.SevenBridgeMixed

/-!
For Section lg:one count the first or second occurrence of a label at
steps d and 2d against one residue. These tests use the actual stripe
capacity. They apply simultaneously to any pairs of disjoint positions.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge15Cross
open Finset CloseRows ShortBound
open scoped BigOperators Classical
noncomputable section

variable {n d k : ℕ} {A G : Family} {X Y R : Block} {a z : ℤ}

open FixedBridgeCross (first second compatible)

private theorem width (hd : 0 < d) (b : ℤ) : (stripe n d b).card ≤ n/d + 1 := by
  have cost := stripe_bound n hd b
  have less : (stripe n d b).card-1 ≤ n/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.sub_mul,one_mul]
    omega
  omega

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

theorem no_single (l : Data n k A G a) (hk : 5 ≤ k) (hd : 0 < d)
    (hu : n/(2*d)+2 < (k-1)/2+(k-1))
    (lower : z ∈ first n d G) (upper : z ∈ first n (2*d) G) :
    ¬ compatible G d z := by
  intro ok
  have h := l.make (by omega : 3*1+2 ≤ k) hd
  have g := l.make (by omega : 3*1+2 ≤ k) (by omega : 0 < 2*d)
  obtain ⟨_,X,hx,zx⟩ := mem_filter.mp lower
  obtain ⟨_,Y,hy,zy⟩ := mem_filter.mp upper
  let R := stripe n (2*d) (lo (core Y))
  have sub : core Y ⊆ R := g.in_stripe (mem_column.mpr ⟨hy,by simp⟩)
  have size := two (show core X ∩ R ⊆ R from inter_subset_right) sub
  have bound : (k-1)/2 ≤ (core X ∩ R).card := half_stripe h (column_of ok hx zx hy zy)
  have small : ((core X ∩ R) ∩ core Y).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans
      (across_count l hk hd hx hy zx zy)
  have Ysize := core_size g hy
  have cap : R.card ≤ n/(2*d)+1 := width g.step_pos _
  omega

theorem no_low (l : Data n k A G a) (hk : 5 ≤ k) (hd : 0 < d)
    (hu : n/(2*d)+4 < 2*((k-1)/2)+(k-1))
    (lower : z ∈ second n d G) (upper : z ∈ first n (2*d) G) :
    ¬ compatible G d z := by
  intro ok
  have h := l.make (by omega : 3*1+2 ≤ k) hd
  have g := l.make (by omega : 3*1+2 ≤ k) (by omega : 0 < 2*d)
  obtain ⟨X,hx,zx,W,cw,zw,diff⟩ := both lower
  have hw := (mem_column.mp cw).1
  obtain ⟨_,Y,hy,zy⟩ := mem_filter.mp upper
  let R := stripe n (2*d) (lo (core Y))
  have sub : core Y ⊆ R := g.in_stripe (mem_column.mpr ⟨hy,by simp⟩)
  have one : ((core X ∩ R) ∩ core Y).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans
      (across_count l hk hd hx hy zx zy)
  have other : ((core W ∩ R) ∩ core Y).card ≤ 1 :=
    (card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans
      (across_count l hk hd hw hy zw zy)
  have size := three inter_subset_right inter_subset_right sub one other
  have total : 2*((k-1)/2)+(k-1) ≤ R.card + 3 := by
    have left : (k-1)/2 ≤ (core X ∩ R).card := half_stripe h (column_of ok hx zx hy zy)
    have right : (k-1)/2 ≤ (core W ∩ R).card := half_stripe h (column_of ok hw zw hy zy)
    have overlap : ((core X ∩ R) ∩ (core W ∩ R)).card ≤ 1 :=
      parallel h hx hw diff zx zw (lo (core Y))
    have union := card_union_add_card_inter (core X ∩ R) (core W ∩ R)
    have base := core_size g hy
    omega
  have cap : R.card ≤ n/(2*d)+1 := width g.step_pos _
  omega

theorem no_high (l : Data n k A G a) (hk : 5 ≤ k) (hd : 0 < d)
    (hu : n/(2*d)+3 < (k-1)/2+2*(k-3))
    (lower : z ∈ first n d G) (upper : z ∈ second n (2*d) G) :
    ¬ compatible G d z := by
  intro ok
  have h := l.make (by omega : 3*1+2 ≤ k) hd
  have g := l.make (by omega : 3*1+2 ≤ k) (by omega : 0 < 2*d)
  obtain ⟨_,X,hx,zx⟩ := mem_filter.mp lower
  obtain ⟨Y,hy,zy,W,cw,zw,diff⟩ := both upper
  have hw := (mem_column.mp cw).1
  let R := stripe n (2*d) (lo (core Y))
  have sub : core Y ⊆ R := g.in_stripe (mem_column.mpr ⟨hy,by simp⟩)
  have one : (core Y ∩ (core X ∩ R)).card ≤ 1 := by
    rw [inter_comm]
    exact (card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans
      (across_count l hk hd hx hy zx zy)
  have other : (core W ∩ (core X ∩ R)).card ≤ 1 := by
    rw [inter_comm]
    exact (card_le_card (inter_subset_inter inter_subset_left Subset.rfl)).trans
      (across_count l hk hd hx hw zx zw)
  have size := three sub (g.in_stripe cw) inter_subset_right one other
  have labels : ({Y,W} : Family) ⊆ fans ({Y,W} : Family) z := by
    intro U hu'
    refine mem_filter.mpr ⟨hu',?_⟩
    rcases mem_insert.mp hu' with rfl | hU
    · exact zy
    rw [mem_singleton.mp hU]
    exact zw
  have sum : 2*(k-3) ≤ (core Y ∪ core W).card := by
    have include' : ({Y,W} : Family) ⊆ atStep G 1 (2*d) :=
      insert_subset hy (singleton_subset_iff.mpr hw)
    have pool (U : Block) (hU : U ∈ ({Y,W} : Family)) : core U ⊆ core Y ∪ core W := by
      rcases mem_insert.mp hU with rfl | hU'
      · exact subset_union_left
      rw [mem_singleton.mp hU']
      exact subset_union_right
    have big := card_le_card labels
    rw [card_pair diff] at big
    have estimate := (Nat.mul_le_mul_right _ big).trans (g.fan pool include' z)
    rw [CloseRows.length,show k - 2*1 - 1 = k-3 by omega] at estimate
    exact estimate
  have total : (k-1)/2+2*(k-3) ≤ R.card + 2 := by
    have left : (k-1)/2 ≤ (core X ∩ R).card := half_stripe h (column_of ok hx zx hy zy)
    omega
  have cap : R.card ≤ n/(2*d)+1 := width g.step_pos _
  omega

theorem pair {V U : Block} (l : Data n k A G a) (hk : 6 ≤ k) (hd : 0 < d)
    (v : V ⊆ board n) (u : U ⊆ board n)
    (no : ∀ ⦃z⦄, z ∈ V → z ∈ U → ¬ compatible G d z) :
    V.card + U.card ≤ n + 3 := by
  have mixed : (V ∩ U).card ≤ 3 := by
    apply SevenBridgeMixed.sharp l hk hd
    intro z hz
    by_contra bad
    apply no (mem_inter.mp hz).1 (mem_inter.mp hz).2
    intro X hx zx Y hy zy
    by_contra ne
    exact bad ⟨X,hx,zx,Y,hy,zy,ne⟩
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add ((card_le_card (union_subset v u)).trans_eq (card_board n)) mixed


end
end Conjectures.Erdos272.Middle.FixedBridge15Cross
