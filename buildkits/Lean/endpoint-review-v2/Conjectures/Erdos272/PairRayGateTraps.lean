module

public import Conjectures.Erdos272.PairRayGateFirst

/-! Grouping the trapped rows by the step of their first progression. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace GatePay
open scoped Classical

variable {n d e k l r q : ℕ} {c a b x y z t p : ℤ} {S T U B C : Block}
variable {F G A : Family} {V Q : Pool} {i j : Pair}

def locked (F : Family) (n : ℕ) (c : ℤ) :=
  (crooked (through F c)).filter fun S => Trapped S c (openings F n c)

def trappedAt (F : Family) (n : ℕ) (c : ℤ) (d : ℕ) :=
  (locked F n c).filter fun S => ∃ y, Gap S c d y

def poolRows (F : Family) (n : ℕ) (c : ℤ) : Family :=
  regular (through F c) ∪ locked F n c

def spent (F : Family) (n : ℕ) (c : ℤ) (d : ℕ) : Pool :=
  tokens (poolRows F n c) c d \ openings F n c

theorem locked_mem (h : S ∈ locked F n c) : S ∈ F :=
  (mem_through.mp (mem_crooked.mp (mem_filter.mp h).1).1).1

theorem locked_trap (h : S ∈ locked F n c) : Trapped S c (openings F n c) :=
  (mem_filter.mp h).2

theorem pool_sub (F : Family) (n : ℕ) (c : ℤ) :
    poolRows F n c ⊆ through F c := by
  intro S h
  rcases mem_union.mp h with h|h
  · exact regular_sub _ h
  · exact (mem_crooked.mp (mem_filter.mp h).1).1

theorem regular_sub_pool (F : Family) (n : ℕ) (c : ℤ) (d : ℕ) :
    byStep (regular (through F c)) d ⊆ poolRows F n c :=
  (byStep_sub ..).trans subset_union_left

theorem locked_index (hb : Inside n F) (hc : c ∈ board n)
    (hs : S ∈ locked F n c) (h : Gap S c d y) : d ∈ Icc 1 ((n-1)/4) := by
  have := mem_board.mp (hb (locked_mem hs) h.finish)
  have := mem_board.mp hc
  have := h.four
  have := h.line.pos
  exact mem_Icc.mpr (by omega)

theorem locked_cover (hf : Good F) (hb : Inside n F) (hc : c ∈ board n) :
    (locked F n c).card ≤ ∑ d ∈ Icc 1 n, (trappedAt F n c d).card := by
  apply count_cover
  intro S hs
  obtain ⟨hm,hn⟩ := mem_crooked.mp (mem_filter.mp hs).1
  obtain ⟨d,y,h⟩ := gap_exists hf hm hn (locked_trap hs)
  have := mem_Icc.mp (locked_index hb hc hs h)
  exact ⟨d,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hs,y,h⟩⟩

theorem long_unique (hf : Good F) (hs : S ∈ locked F n c) (ht : T ∈ locked F n c)
    (h : Gap S c d y) (h' : Gap T c d z) (hy : y ≠ c+4*d) (hz : z ≠ c+4*d) :
    S = T := by
  rcases lt_trichotomy y z with hlt|rfl|hgt
  · exact (hy (h.earlier hf (locked_mem hs) (h'.opening (locked_trap ht)) hlt)).elim
  · exact h.unique h' hf (locked_mem hs) (locked_mem ht)
  · exact (hz (h'.earlier hf (locked_mem ht) (h.opening (locked_trap hs)) hgt)).elim

theorem trap_count (hf : Good F) (n : ℕ) (c : ℤ) (d : ℕ) :
    (trappedAt F n c d).card ≤ 2 ∧
    (2 ≤ (trappedAt F n c d).card →
      (∃ S ∈ locked F n c, Gap S c d (c+4*d)) ∧
      (∃ T ∈ locked F n c, ∃ z, Gap T c d z ∧ c+4*d < z)) := by
  let A := trappedAt F n c d
  let P := fun S => Gap S c d (c+4*d)
  have h1 : (A.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨hs,h⟩ := mem_filter.mp hs
    obtain ⟨ht,h'⟩ := mem_filter.mp ht
    exact Gap.unique h h' hf (locked_mem (mem_filter.mp hs).1) (locked_mem (mem_filter.mp ht).1)
  have h2 : (A.filter (fun S => ¬ P S)).card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨hs,hns⟩ := mem_filter.mp hs
    obtain ⟨ht,hnt⟩ := mem_filter.mp ht
    obtain ⟨hs,y,h⟩ := mem_filter.mp hs
    obtain ⟨ht,z,h'⟩ := mem_filter.mp ht
    exact long_unique hf hs ht h h' (fun he => hns (show Gap S c d (c+4*d) from he ▸ h))
      (fun he => hnt (show Gap T c d (c+4*d) from he ▸ h'))
  have hc := card_filter_add_card_filter_not (s := A) P
  refine ⟨show A.card ≤ 2 by omega, ?_⟩
  intro ht
  change 2 ≤ A.card at ht
  obtain ⟨S,hS⟩ := card_pos.mp (show 0 < (A.filter P).card by omega)
  obtain ⟨T,hT⟩ := card_pos.mp (show 0 < (A.filter (fun S => ¬ P S)).card by omega)
  obtain ⟨hs,h⟩ := mem_filter.mp hS
  obtain ⟨ht,hnt⟩ := mem_filter.mp hT
  obtain ⟨ht,z,h'⟩ := mem_filter.mp ht
  have hz : z ≠ c+4*d := fun he => hnt (show Gap T c d (c+4*d) from he ▸ h')
  exact ⟨⟨S,(mem_filter.mp hs).1,h⟩,⟨T,ht,z,h',lt_of_le_of_ne h'.four hz.symm⟩⟩

end GatePay

end
end Conjectures.Erdos272
