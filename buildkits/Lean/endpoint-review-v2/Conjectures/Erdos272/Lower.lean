module

public import Conjectures.Erdos272.Window

/-! Szabó's lower bound for every positive integer and its optimality among stars. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


def middle (n : ℕ) : ℤ := ((n+1)/2 : ℕ)
def radii (n : ℕ) : Finset ℕ := Icc 1 ((n-1)/4)
def addLong (n : ℕ) : Family := (radii n).biUnion (windows (middle n))
def dropShort (n : ℕ) : Family := (radii n).biUnion (omitTriples (middle n))
def kept (n : ℕ) : Family := shortFamily n (middle n) \ dropShort n
def construction (n : ℕ) := kept n ∪ addLong n

theorem middle_mem (hn : 1 ≤ n) : middle n ∈ board n := by
  rw [mem_board,middle]; omega

@[simp] theorem mem_radii : d ∈ radii n ↔ 1 ≤ d ∧ d ≤ (n-1)/4 := mem_Icc

theorem add_props (h : S ∈ addLong n) :
    AP S ∧ 4 ≤ S.card ∧ middle n ∈ S ∧ S ⊆ board n := by
  obtain ⟨d,hd,ht⟩ := mem_biUnion.mp h
  obtain ⟨hp,hu⟩ := mem_radii.mp hd
  obtain ⟨hl,hc,hx,hs⟩ := window_props hp ht
  refine ⟨hl.ap,hc,hx,fun x hk => ?_⟩
  have hmem := hs hk
  simp only [win5,middle,mem_insert,mem_singleton] at hmem
  rw [mem_board]; omega

theorem kept_props (hn : 1 ≤ n) (h : S ∈ kept n) :
    S ⊆ board n ∧ middle n ∈ S ∧ S.card ≤ 3 :=
  short_props (middle_mem hn) (mem_sdiff.mp h).1

theorem mixed_ok (hn : 1 ≤ n) (hs : S ∈ kept n) (ht : T ∈ addLong n) :
    AP (S ∩ T) := by
  obtain ⟨d,hd,h⟩ := mem_biUnion.mp ht
  obtain ⟨hs,hn'⟩ := mem_sdiff.mp hs
  exact window_short (middle_mem hn) (mem_radii.mp hd).1 hs h
    (fun hx => hn' (mem_biUnion.mpr ⟨d,hd,hx⟩))

theorem construction_good (hn : 1 ≤ n) : Good (construction n) := by
  intro S hs T ht hne
  rcases mem_union.mp hs with h1|h1 <;> rcases mem_union.mp ht with h2|h2
  · exact short_good (middle_mem hn) (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1 hne
  · exact mixed_ok hn h1 h2
  · rw [inter_comm]; exact mixed_ok hn h2 h1
  · obtain ⟨ha,_,hc,_⟩ := add_props h1
    obtain ⟨hb,_,hd,_⟩ := add_props h2
    exact ha.inter hb ⟨_,mem_inter.mpr ⟨hc,hd⟩⟩

theorem construction_star (hn : 1 ≤ n) : Star (construction n) (middle n) := by
  intro S hs
  rcases mem_union.mp hs with h|h
  · exact (kept_props hn h).2.1
  · exact (add_props h).2.2.1

theorem construction_inside (hn : 1 ≤ n) : Inside n (construction n) := by
  intro S hs
  rcases mem_union.mp hs with h|h
  · exact (kept_props hn h).1
  · exact (add_props h).2.2.2

theorem add_count (n : ℕ) : (addLong n).card = (n-1)/4*3 := by
  have h : (↑(radii n) : Set ℕ).PairwiseDisjoint (windows (middle n)) := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro S hs ht
    obtain ⟨ha,hc,_⟩ := window_props (mem_radii.mp hi).1 hs
    obtain ⟨hb,_,_⟩ := window_props (mem_radii.mp hj).1 ht
    exact hne ((ha.step_eq (by omega)).symm.trans (hb.step_eq (by omega)))
  rw [addLong,card_biUnion h, sum_congr rfl
    (show ∀ i ∈ radii n, (windows (middle n) i).card = 3 from fun i hi =>
      windows_three _ (mem_radii.mp hi).1)]
  simp [radii,Nat.card_Icc]

theorem drop_count (n : ℕ) : (dropShort n).card ≤ (n-1)/4*2 := by
  have h := card_biUnion_le_card_mul (radii n) (omitTriples (middle n)) 2
    (fun _ _ => card_le_two)
  simpa [dropShort,radii,Nat.card_Icc] using h

theorem construction_card (hn : 1 ≤ n) : (construction n).card = szabo n := by
  apply le_antisymm (sharp_star_bound (construction_good hn) (construction_inside hn)
    (construction_star hn))
  have hd : Disjoint (kept n) (addLong n) := by
    apply disjoint_left.mpr
    intro S hs ht
    have hl := (kept_props hn hs).2.2
    have hu := (add_props ht).2.1
    omega
  rw [construction,card_union_of_disjoint hd,add_count,kept]
  have h := card_le_card_sdiff_add_card (s := shortFamily n (middle n)) (t := dropShort n)
  rw [short_card (middle_mem hn)] at h
  have := drop_count n
  unfold szabo
  omega

theorem szabo_eq (hn : 1 ≤ n) : szabo n = n.choose 2 + (n+3)/4 := by
  unfold szabo base; omega

/-- The original unrestricted lower bound, written with the integer ceiling. -/
theorem szabo_lower (hn : 1 ≤ n) :
    ∃ F, Inside n F ∧ Good F ∧ F.card = n.choose 2 + (n+3)/4 :=
  ⟨construction n,construction_inside hn,construction_good hn,
    (construction_card hn).trans (szabo_eq hn)⟩

/-- The sharp maximum with a common element (Szabó, Yang). -/
theorem star_exact (hn : 1 ≤ n) :
    IsGreatest {k : ℕ | ∃ F c, Inside n F ∧ Good F ∧ Star F c ∧ F.card = k}
      (n.choose 2 + (n+3)/4) := by
  rw [← szabo_eq hn]
  refine ⟨⟨_,_,construction_inside hn,construction_good hn,construction_star hn,
    construction_card hn⟩,?_⟩
  rintro k ⟨F,c,hb,hf,hc,rfl⟩
  exact sharp_star_bound hf hb hc

end
end Conjectures.Erdos272
