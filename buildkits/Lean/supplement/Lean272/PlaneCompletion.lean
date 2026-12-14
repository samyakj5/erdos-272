module

public import Conjectures.Erdos272.Basic

/-! The completion step of low60, Lemma lg:plane-price.
Only intersections among the six-point lines are used. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PlaneCompletion
open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]
variable {U W L : Finset α} {F : Finset (Finset α)} {x : α}

/-- Points other than x lying on some old line through x. -/
def neighbours (F : Finset (Finset α)) (x : α) : Finset α :=
  (F.filter fun A => x ∈ A).biUnion fun A => A.erase x

/-- Keep x and the points missed by every old line through x. -/
def newLine (U : Finset α) (F : Finset (Finset α)) (x : α) : Finset α :=
  U \ neighbours F x

theorem mem_newLine (hx : x ∈ U) : x ∈ newLine U F x := by
  refine mem_sdiff.mpr ⟨hx, ?_⟩
  intro h
  obtain ⟨A, _, ha⟩ := mem_biUnion.mp h
  exact (mem_erase.mp ha).1 rfl

theorem neighbours_subset (hsub : ∀ A ∈ F, A ⊆ U) : neighbours F x ⊆ U := by
  intro y hy
  obtain ⟨A, ha, hyA⟩ := mem_biUnion.mp hy
  exact hsub A (mem_filter.mp ha).1 (mem_erase.mp hyA).2

/-- Each line through x contributes k points of W off x. These contributions
are disjoint since x is already the unique intersection of any two such lines. -/
theorem card_neighbours_inter
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    {k : ℕ} (htrace : ∀ A ∈ F, x ∈ A → (A.erase x ∩ W).card = k) :
    (neighbours F x ∩ W).card = (F.filter fun A => x ∈ A).card * k := by
  let D := F.filter fun A => x ∈ A
  let f := fun A : Finset α => A.erase x ∩ W
  have hd : Set.PairwiseDisjoint (↑D : Set (Finset α)) f := by
    intro A ha B hb hne
    obtain ⟨haF, hxa⟩ := mem_filter.mp ha
    obtain ⟨hbF, hxb⟩ := mem_filter.mp hb
    apply disjoint_left.mpr
    intro y hya hyb
    obtain ⟨hyx, hya'⟩ := mem_erase.mp (mem_inter.mp hya).1
    have hyb' := (mem_erase.mp (mem_inter.mp hyb).1).2
    obtain ⟨z, hz⟩ := card_eq_one.mp (hone A haF B hbF hne)
    have hxz : x ∈ A ∩ B := mem_inter.mpr ⟨hxa, hxb⟩
    have hyz : y ∈ A ∩ B := mem_inter.mpr ⟨hya', hyb'⟩
    rw [hz, mem_singleton] at hxz hyz
    exact hyx (hyz.trans hxz.symm)
  have heq : neighbours F x ∩ W = D.biUnion f := by
    ext y
    constructor
    · intro h
      obtain ⟨hy, hw⟩ := mem_inter.mp h
      obtain ⟨A, ha, hyA⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨A, ha, mem_inter.mpr ⟨hyA, hw⟩⟩
    · intro h
      obtain ⟨A, ha, hyA⟩ := mem_biUnion.mp h
      obtain ⟨hy, hw⟩ := mem_inter.mp hyA
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨A, ha, hy⟩, hw⟩
  rw [heq, card_biUnion hd]
  calc
    _ = ∑ _A ∈ D, k := by
      apply sum_congr rfl
      intro A ha
      exact htrace A (mem_filter.mp ha).1 (mem_filter.mp ha).2
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem card_neighbours (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1) (x : α) :
    (neighbours F x).card = (F.filter fun A => x ∈ A).card * 5 := by
  have heq : neighbours F x ∩ U = neighbours F x := by
    ext y
    exact ⟨fun h => (mem_inter.mp h).1,
      fun h => mem_inter.mpr ⟨h, neighbours_subset hsub h⟩⟩
  rw [← heq]
  apply card_neighbours_inter hone
  intro A ha hx
  have he : A.erase x ∩ U = A.erase x := by
    ext y
    exact ⟨fun h => (mem_inter.mp h).1,
      fun h => mem_inter.mpr ⟨h, hsub A ha (mem_erase.mp h).2⟩⟩
  rw [he, card_erase_of_mem hx, hsize A ha]

theorem card_newLine (hU : U.card = 31) (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    (hdeg : (F.filter fun A => x ∈ A).card = 5) :
    (newLine U F x).card = 6 := by
  rw [newLine, card_sdiff_of_subset (neighbours_subset hsub),
    card_neighbours hsub hsize hone, hU, hdeg]

/-- A line through x has all five other points in the deleted set.
A line avoiding x has one deleted point on each of the five lines through x. -/
theorem card_inter_newLine (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    (hdeg : (F.filter fun A => x ∈ A).card = 5) (hL : L ∈ F) :
    (L ∩ newLine U F x).card = 1 := by
  have hc : (neighbours F x ∩ L).card = 5 := by
    by_cases hx : x ∈ L
    · have he : neighbours F x ∩ L = L.erase x := by
        ext y
        constructor
        · intro h
          obtain ⟨hy, hyL⟩ := mem_inter.mp h
          obtain ⟨A, _, hyA⟩ := mem_biUnion.mp hy
          exact mem_erase.mpr ⟨(mem_erase.mp hyA).1, hyL⟩
        · intro hy
          exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨L, mem_filter.mpr ⟨hL, hx⟩, hy⟩,
            (mem_erase.mp hy).2⟩
      rw [he, card_erase_of_mem hx, hsize L hL]
    · have ht (A : Finset α) (ha : A ∈ F) (hxa : x ∈ A) :
          (A.erase x ∩ L).card = 1 := by
        have he : A.erase x ∩ L = A ∩ L := by
          ext y
          constructor
          · intro h
            obtain ⟨hy, hyL⟩ := mem_inter.mp h
            exact mem_inter.mpr ⟨(mem_erase.mp hy).2, hyL⟩
          · intro h
            obtain ⟨hy, hyL⟩ := mem_inter.mp h
            have hne : y ≠ x := fun he => hx (he ▸ hyL)
            exact mem_inter.mpr ⟨mem_erase.mpr ⟨hne, hy⟩, hyL⟩
        rw [he]
        exact hone A ha L hL (fun h => hx (h ▸ hxa))
      rw [card_neighbours_inter hone ht, hdeg]
  have he : L ∩ newLine U F x = L \ (neighbours F x ∩ L) := by
    ext y
    constructor
    · intro h
      obtain ⟨hy, hw⟩ := mem_inter.mp h
      exact mem_sdiff.mpr ⟨hy, fun h' => (mem_sdiff.mp hw).2 (mem_inter.mp h').1⟩
    · intro h
      obtain ⟨hy, hn⟩ := mem_sdiff.mp h
      exact mem_inter.mpr ⟨hy, mem_sdiff.mpr ⟨hsub L hL hy,
        fun h' => hn (mem_inter.mpr ⟨h', hy⟩)⟩⟩
  rw [he, card_sdiff_of_subset inter_subset_right, hsize L hL, hc]

/-- Adding the constructed line increases the count by one and preserves
all three hypotheses needed for the next step. -/
theorem extend (hU : U.card = 31) (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    (hdeg : (F.filter fun A => x ∈ A).card = 5) :
    ∃ G : Finset (Finset α), F ⊆ G ∧ G.card = F.card + 1 ∧
      (∀ A ∈ G, A ⊆ U) ∧ (∀ A ∈ G, A.card = 6) ∧
      (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card = 1) := by
  let N := newLine U F x
  have hn : N.card = 6 := card_newLine hU hsub hsize hone hdeg
  have hi (A : Finset α) (ha : A ∈ F) : (A ∩ N).card = 1 :=
    card_inter_newLine hsub hsize hone hdeg ha
  have hf : N ∉ F := by
    intro h
    have hh := hi N h
    rw [inter_self, hn] at hh
    exact (by decide : (6 : ℕ) ≠ 1) hh
  refine ⟨insert N F, subset_insert _ _, card_insert_of_notMem hf, ?_, ?_, ?_⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl | ha
    · exact fun _ hy => (mem_sdiff.mp hy).1
    exact hsub A ha
  · intro A ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hn
    exact hsize A ha
  intro A ha B hb hne
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
  · exact (hne rfl).elim
  · rw [inter_comm]
    exact hi B hb
  · exact hi A ha
  exact hone A ha B hb hne

/-- Repeat the extension until there are 31 lines. The supplied witness
lemma has the hypotheses of the deficiency count in lg:plane-price. -/
theorem complete (hU : U.card = 31)
    (witness : ∀ {G : Finset (Finset α)}, (∀ A ∈ G, A ⊆ U) →
      (∀ A ∈ G, A.card = 6) → (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card = 1) →
      26 ≤ G.card → G.card < 31 → ∃ x ∈ U, (G.filter fun A => x ∈ A).card = 5)
    (hsub : ∀ A ∈ F, A ⊆ U) (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    (hlo : 26 ≤ F.card) (hhi : F.card ≤ 31) :
    ∃ G : Finset (Finset α), F ⊆ G ∧ G.card = 31 ∧
      (∀ A ∈ G, A ⊆ U) ∧ (∀ A ∈ G, A.card = 6) ∧
      (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card = 1) := by
  have aux (d : ℕ) : ∀ H : Finset (Finset α), F ⊆ H → H.card + d = 31 →
      (∀ A ∈ H, A ⊆ U) → (∀ A ∈ H, A.card = 6) →
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card = 1) →
      ∃ G : Finset (Finset α), F ⊆ G ∧ G.card = 31 ∧
        (∀ A ∈ G, A ⊆ U) ∧ (∀ A ∈ G, A.card = 6) ∧
        (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card = 1) := by
    induction d with
    | zero =>
      intro H hFH hc hs hn hi
      exact ⟨H, hFH, by omega, hs, hn, hi⟩
    | succ d ih =>
      intro H hFH hc hs hn hi
      obtain ⟨x, _, hx⟩ := witness hs hn hi (hlo.trans (card_le_card hFH)) (by omega)
      obtain ⟨J, hHJ, hj, hs', hn', hi'⟩ := extend hU hs hn hi hx
      exact ih J (hFH.trans hHJ) (by omega) hs' hn' hi'
  exact aux (31 - F.card) F Subset.rfl (by omega) hsub hsize hone

/-- In the terminal system, degree six at x already suffices to cover
every pair through x. The neighbourhood has 30 distinct other points. -/
theorem unique_line (hU : U.card = 31) (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    (hx : x ∈ U) (hdeg : (F.filter fun A => x ∈ A).card = 6)
    {y : α} (hy : y ∈ U) (hxy : x ≠ y) :
    ∃! A : Finset α, A ∈ F ∧ x ∈ A ∧ y ∈ A := by
  have he : neighbours F x = U.erase x := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨A, _, hza⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨(mem_erase.mp hza).1, neighbours_subset hsub hz⟩
    rw [card_erase_of_mem hx, hU, card_neighbours hsub hsize hone, hdeg]
  have hmem : y ∈ neighbours F x := he.symm ▸ mem_erase.mpr ⟨hxy.symm, hy⟩
  obtain ⟨A, ha, hya⟩ := mem_biUnion.mp hmem
  obtain ⟨haF, hxa⟩ := mem_filter.mp ha
  have hya' := (mem_erase.mp hya).2
  refine ⟨A, ⟨haF, hxa, hya'⟩, ?_⟩
  rintro B ⟨hbF, hxb, hyb⟩
  by_contra hne
  obtain ⟨z, hz⟩ := card_eq_one.mp (hone B hbF A haF hne)
  have hxz : x ∈ B ∩ A := mem_inter.mpr ⟨hxb, hxa⟩
  have hyz : y ∈ B ∩ A := mem_inter.mpr ⟨hyb, hya'⟩
  rw [hz, mem_singleton] at hxz hyz
  exact hxy (hxz.trans hyz.symm)

end Conjectures.Erdos272.Middle.PlaneCompletion
