module

public import LeanNext.TriangleGrid
public import LeanNext.PairDiscard

/-!
paper/tex/pairs.tex, Proposition pairs-pre, lines 575–597.
A present long interval through the chosen pair removes the possible
excess in the triangle count by the exception estimate (eq:pairs-exc).
The argument works for either adjacent pair, including ties for closest.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TrianglePresent
open Finset TriangleCost
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {S : Block} {n m : ℕ} {a b x y z : ℤ}

/-- A fixed pair may be treated as two common positions of the family
of avoiders of a new, unused point. Its deletion gives back the full
board of n positions. -/
theorem pair_union (hf : Good F) (hb : Inside n F) (ha : a ∈ board n) (hb' : b ∈ board n)
    (ab : a ≠ b) :
    (crooked (through (through F a) b)).card +
      ((regular (through (through F a) b)).biUnion id).card ≤
      n + PairRay.exceptionCost (b-a).natAbs := by
  let G := through (through F a) b
  let c : ℤ := (n : ℤ)+1
  have sub : G ⊆ F := (through_sub (through F a) b).trans (through_sub F a)
  have extBoard : board n ⊆ board (n+1) := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := mem_board.mp ht
    exact mem_board.mpr ⟨h₁,by omega⟩
  have inside : Inside (n+1) G := fun _ hs => (hb (sub hs)).trans extBoard
  have hc : c ∈ board (n+1) := by
    unfold c
    rw [mem_board]
    omega
  have eq : avoids G c = G := by
    apply Subset.antisymm (avoids_sub ..)
    intro T ht
    refine mem_avoids.mpr ⟨ht,?_⟩
    intro h
    have limit := (mem_board.mp (hb (sub ht) h)).2
    unfold c at limit
    omega
  have ax : a ∈ available G c (n+1) := by
    apply mem_available.mpr
    refine ⟨extBoard ha,?_⟩
    rw [eq]
    exact fun _ hs => (mem_through.mp (mem_through.mp hs).1).2
  have bx : b ∈ available G c (n+1) := by
    apply mem_available.mpr
    refine ⟨extBoard hb',?_⟩
    rw [eq]
    exact fun _ hs => (mem_through.mp hs).2
  have h := PairDiscard.outside_union (hf.sub sub) inside hc ax bx ab
  rw [eq,Nat.add_sub_cancel] at h
  exact h

/-- At most three positions can be outside a present regular row of
length at least n−3. The remaining crooked rows incur divisor charges. -/
theorem long_crooked (hf : Good F) (hb : Inside n F) (hn : 6 ≤ n)
    (ab : a ≠ b) (hs : S ∈ F) (hap : AP S) (long : n-3 ≤ S.card)
    (ha : a ∈ S) (hb' : b ∈ S) :
    (crooked (through (through F a) b)).card ≤
      3 + PairRay.exceptionCost (b-a).natAbs := by
  have row : S ∈ regular (through (through F a) b) :=
    mem_regular.mpr ⟨mem_through.mpr ⟨mem_through.mpr ⟨hs,ha⟩,hb'⟩,hap,by omega⟩
  have sub : S ⊆ (regular (through (through F a) b)).biUnion id :=
    fun _ ht => mem_biUnion.mpr ⟨S,row,ht⟩
  have occupy := card_le_card sub
  have bound := pair_union hf hb (hb hs ha) (hb hs hb') ab
  omega

/-- A nonregular row through a fixed pair is either crooked or that
pair itself. -/
private theorem piece_le (F : Family) (ab : a ≠ b) :
    (piece F a b).card ≤ (crooked (through (through F a) b)).card + 1 := by
  have sub : piece F a b ⊆ insert ({a,b} : Block) (crooked (through (through F a) b)) := by
    intro T ht
    obtain ⟨h,ha,hb⟩ := mem_filter.mp ht
    obtain ⟨hs,miss⟩ := mem_sdiff.mp h
    by_cases hsz : 3 ≤ T.card
    · exact mem_insert.mpr (.inr (mem_crooked.mpr
        ⟨mem_through.mpr ⟨mem_through.mpr ⟨hs,ha⟩,hb⟩,
          fun ap => miss (mem_regular.mpr ⟨hs,ap,hsz⟩)⟩))
    have two : ({a,b} : Block).card = 2 := by simp [ab]
    exact mem_insert.mpr (.inl (eq_of_subset_of_card_le
      (insert_subset ha (singleton_subset_iff.mpr hb)) (by omega)).symm)
  exact (card_le_card sub).trans (card_insert_le ..)

/-- Record the three contributions separately so a saving on one of
them is retained even when the other two attain their full allowances. -/
private theorem components (ht : PairShape.Triangle F n x y z) :
    F.card ≤ (regular F).card + (piece F x y).card + (piece F x z).card +
      (piece F y z).card := by
  have sub : F \ regular F ⊆ (piece F x y ∪ piece F x z) ∪ piece F y z := by
    intro T ht'
    rcases ht.cover T (mem_sdiff.mp ht').1 with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht',h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht',h⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨ht',h⟩)
  have h₁ := (card_le_card sub).trans (card_union_le _ _)
  have h₂ := card_union_le (piece F x y) (piece F x z)
  have splitCard := card_sdiff_add_card_eq_card (regular_sub F)
  omega

theorem piece_discount (hf : Good F) (hb : Inside n F) (hn : 6 ≤ n)
    (ab : a ≠ b) (hs : S ∈ F) (hap : AP S) (long : n-3 ≤ S.card)
    (ha : a ∈ S) (hb' : b ∈ S) :
    (piece F a b).card + (n-5-PairRay.exceptionCost (b-a).natAbs) ≤ n-1 := by
  have base := piece_bound hf hb ab
  have one := piece_le F ab
  have save := long_crooked hf hb hn ab hs hap long ha hb'
  omega

/-- The present-interval alternative. The extra term on the left can
be compared directly to the excess above the target. -/
theorem present_bound (hf : Good F) (hb : Inside (m+1) F)
    (ht : PairShape.Triangle F (m+1) x y z) (hm : 21 ≤ m)
    (pair : (a = x ∧ b = y) ∨ (a = y ∧ b = z))
    (present : ∃ S ∈ F, Line S 1 ∧ m+1-3 ≤ S.card ∧ a ∈ S ∧ b ∈ S) :
    F.card + (m+1-5-PairRay.exceptionCost (b-a).natAbs) ≤
      (∑ d ∈ Icc 1 (m/2), TriangleGrid.cost (m+1) d x y z) + 3*m := by
  obtain ⟨T,hs,hl,long,ha,hb'⟩ := present
  have ab : a ≠ b := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ht.lt_xy.ne
    exact ht.lt_yz.ne
  have saving := piece_discount hf hb (by omega) ab hs hl.ap long ha hb'
  have all := components ht
  have reg := TriangleGrid.regular_bound hf hb ht
  have outer := piece_bound hf hb (ht.lt_xy.trans ht.lt_yz).ne
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have right := piece_bound hf hb ht.lt_yz.ne
    omega
  have left := piece_bound hf hb ht.lt_xy.ne
  omega

end
end Conjectures.Erdos272.Middle.TrianglePresent
