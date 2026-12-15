module

public import LeanNext.ShortPairRebateAtlas
public import LeanNext.LargeHeightGrid

/-! If the pivot has room for eight grid points on either side and
eleven on one, adjoin the 90 intervals of lengths 3 through 15 on
the resulting twenty-point window. They create at most 1140 covered
triples. Near an end use the full count of endpoint choices instead. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ShortPairRebate
open Finset Holes WorstPoint
open scoped BigOperators Classical
noncomputable section

variable {F G A : Family} {n d b s a e : ℕ} {p : ℤ}

private def tiles (a e : ℕ) : Finset (ℕ × ℕ) :=
  (range (a+1) ×ˢ range (e+1)).filter fun q => 2 ≤ q.1+q.2 ∧ q.1+q.2 ≤ 14

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
private theorem sizes : (tiles 8 11).card = 90 ∧ (tiles 11 8).card = 90 := by
  decide +kernel

private def row (p : ℤ) (q : ℕ × ℕ) := Icc (p-q.1) (p+q.2)

private theorem row_inj (p : ℤ) : Function.Injective (row p) := by
  intro u v eq
  have l (q : ℕ × ℕ) : p-q.1 ∈ row p q := mem_Icc.mpr (by omega)
  have r (q : ℕ × ℕ) : p+q.2 ∈ row p q := mem_Icc.mpr (by omega)
  have h1 := (mem_Icc.mp (show p-u.1 ∈ row p v by rw [← eq]; exact l u)).1
  have h2 := (mem_Icc.mp (show p-v.1 ∈ row p u by rw [eq]; exact l v)).1
  have h3 := (mem_Icc.mp (show p+u.2 ∈ row p v by rw [← eq]; exact r u)).2
  have h4 := (mem_Icc.mp (show p+v.2 ∈ row p u by rw [eq]; exact r v)).2
  exact Prod.ext (by omega) (by omega)

private theorem pad (atlas : Atlas b A p) (large : ∀ I ∈ A, 16 ≤ I.card)
    (left : (a:ℤ) < p) (right : p+e ≤ (b:ℤ)) (span : a+e = 19)
    (count : (tiles a e).card = 90) (s : ℕ) :
    s*(A.card+90) ≤ (LargeHeightFrame.intervals A).card + LargeHeightGrid.cap b s + 1140 := by
  let P := (tiles a e).image (row p)
  let D : Block := Icc (p-a) (p+e)
  have features (I : Block) (hi : I ∈ P) :
      I ⊆ D ∧ Line I 1 ∧ p ∈ I ∧ 3 ≤ I.card ∧ I.card ≤ 15 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    simp only [tiles,mem_filter,mem_product,mem_range] at hq
    refine ⟨?_,ap_Icc (by omega),mem_Icc.mpr (by omega),?_⟩
    · intro z hz
      have := mem_Icc.mp hz
      apply mem_Icc.mpr
      omega
    rw [row,Int.card_Icc]
    omega
  have cover : Atlas b (A ∪ P) p := by
    constructor
    · intro I hi z hz
      rcases mem_union.mp hi with h|h
      · exact atlas.inside h hz
      have := mem_Icc.mp ((features I h).1 hz)
      apply mem_board.mpr
      omega
    · intro I hi
      rcases mem_union.mp hi with h|h
      · exact atlas.line h
      exact (features I h).2.1
    intro I hi
    rcases mem_union.mp hi with h|h
    · exact atlas.centre h
    exact (features I h).2.2.1
  have lower (I : Block) (hi : I ∈ A ∪ P) : 3 ≤ I.card := by
    rcases mem_union.mp hi with h|h
    · exact le_trans (by decide : 3 ≤ 16) (large I h)
    exact (features I h).2.2.2.1
  have separate : Disjoint A P := by
    refine disjoint_left.mpr ?_
    intro I ha hp
    have := large I ha
    have := (features I hp).2.2.2.2
    omega
  have sizeP : P.card = 90 := (card_image_of_injective _ (row_inj p)).trans count
  have sizeD : D.card = 20 := by rw [show D = Icc (p-a) (p+e) from rfl,Int.card_Icc]; omega
  have extra : (LargeHeightFrame.intervals (A ∪ P)).card ≤ (LargeHeightFrame.intervals A).card + (powersetCard 3 D).card := by
    apply count_union
    intro T ht
    obtain ⟨I,hi,sub⟩ := mem_biUnion.mp ht
    rcases mem_union.mp hi with h|h
    · exact .inl (mem_biUnion.mpr ⟨I,h,sub⟩)
    obtain ⟨inc,three⟩ := mem_powersetCard.mp sub
    exact .inr (mem_powersetCard.mpr ⟨inc.trans (features I h).1,three⟩)
  rw [card_powersetCard,sizeD,show (20:ℕ).choose 3 = 1140 by decide] at extra
  have funded := LargeHeightGrid.bill cover lower s
  rw [card_union_of_disjoint separate,sizeP] at funded
  omega

private theorem near (atlas : Atlas b A p) (edge : p ≤ 8 ∨ (b:ℤ) < p+8) :
    A.card ≤ 8*b := by
  by_cases many : A.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp many]
  obtain ⟨S,hs⟩ := many
  have point := mem_board.mp (atlas.inside hs (atlas.centre hs))
  have count : A.card ≤ (Icc (1:ℤ) p ×ˢ Icc p (b:ℤ)).card := by
    apply count_inj (fun I => (lo I,hi I))
    · intro I hiA
      have bounds := (atlas.line hiA).bounds (atlas.inside hiA)
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨bounds.1,lo_le (atlas.centre hiA)⟩,
        mem_Icc.mpr ⟨le_hi (atlas.centre hiA),bounds.2.1⟩⟩
    intro I hiA J hjA eq
    exact (atlas.line hiA).ext (atlas.line hjA) (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  rw [card_product,Int.card_Icc,Int.card_Icc] at count
  rcases edge with h|h
  · exact count.trans (Nat.mul_le_mul (by omega) (by omega))
  rw [Nat.mul_comm 8 b]
  exact count.trans (Nat.mul_le_mul (by omega) (by omega))

theorem bill (atlas : Atlas b A p) (large : ∀ I ∈ A, 16 ≤ I.card)
    (wide : 22 ≤ b) (ok : s*(8*b+90) ≤ LargeHeightGrid.cap b s + 1140) :
    s*(A.card+90) ≤ (LargeHeightFrame.intervals A).card + LargeHeightGrid.cap b s + 1140 := by
  by_cases edge : p ≤ 8 ∨ (b:ℤ) < p+8
  · have := Nat.mul_le_mul_left s (Nat.add_le_add_right (near atlas edge) 90)
    omega
  by_cases room : p+11 ≤ (b:ℤ)
  · exact pad atlas large (a := 8) (e := 11) (by omega) (by omega) (by decide) sizes.1 s
  exact pad atlas large (a := 11) (e := 8) (by omega) (by omega) (by decide) sizes.2 s

theorem step (hf : Good F) (hb : Inside n F) (hd : 0 < d)
    (sub : G ⊆ longProgressions F 16 d) (s : ℕ) (wide : 22 ≤ (n-1)/d+1)
    (ok : s*(8*((n-1)/d+1)+90) ≤ LargeHeightGrid.cap ((n-1)/d+1) s + 1140) :
    s*(G.card+90) ≤ (LargeHeightFrame.intervals G).card + LargeHeightGrid.cap ((n-1)/d+1) s + 1140 := by
  obtain ⟨A,p,atlas,eq,large,shrink⟩ := ShortPairRebateAtlas.compress hf hb hd sub
  rw [← eq]
  exact (bill atlas large wide ok).trans
    (Nat.add_le_add_right (Nat.add_le_add_right shrink _) _)

end
end Conjectures.Erdos272.Middle.ShortPairRebate
