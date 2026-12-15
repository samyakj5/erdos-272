module

public import LeanNext.LargeHeightSepArithmetic
public import LeanNext.HeightCompression
public import LeanNext.HeightCrossing

/-!
Proposition lg:separator of paper/tex/large.tex. Compress the endpoint
rectangle simultaneously along all the exposed separator lines. The
central segment contributes at most its own length in possible labels.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightSeparator
open Finset WorstPoint Holes CloseRows ShortBound
open IntervalCells (endpoints)
open LargeHeightSepArithmetic (wide compressed)
open scoped Classical
noncomputable section

variable {F A : Family} {n d : ℕ} {c o : ℤ} {W Z : Block}

/-- Positions marked by a one-label row. -/
def labels (F : Family) (c : ℤ) := (near (gaps F c) 1).biUnion fringe

theorem cover (F : Family) (c : ℤ) (S : Block) (hs : S ∈ near (gaps F c) 1) :
    fringe S ⊆ labels F c :=
  fun _ hy => mem_biUnion.mpr ⟨S,hs,hy⟩

def Marked (F : Family) (d : ℕ) (y : ℤ) : Prop :=
  ∃ S ∈ F, (fringe S).card ≤ 1 ∧ 4 ≤ (core S).card ∧
    step (core S) ≤ d ∧ y ∈ fringe S

theorem marked (w : Witness F n c W) (height : 6 ≤ W.card)
    (y : ℤ) (hy : y ∈ labels F c) : Marked F (n/(W.card-2)) y := by
  obtain ⟨S,hs,hy⟩ := mem_biUnion.mp hy
  obtain ⟨hg,hf⟩ := mem_filter.mp hs
  have havoids := (mem_crooked.mp hg).1
  have mem := avoids_sub _ _ havoids
  have big := w.lower _ havoids
  have eq := core_card S
  unfold f at hf
  have lp := (core_longest (card_pos.mp (by omega : 0 < S.card))).ap.line
  have room := (lp.bounds ((core_sub S).trans (w.inside mem))).2.2
  refine ⟨S,mem,hf,by omega,?_,hy⟩
  apply (Nat.le_div_iff_mul_le (by omega : 0 < W.card-2)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (show W.card-2 ≤ (core S).card-1 by omega)).trans room.le

theorem endpoint_count (atlas : Atlas n A o) : (endpoints A).card = A.card := by
  apply card_image_of_injOn
  intro S hs T ht he
  exact (atlas.line hs).ext (atlas.line ht) (congrArg Prod.fst he) (congrArg Prod.snd he)

set_option maxHeartbeats 3000000 in
theorem geometry (hf : Good F) (hb : Inside n F) (sub : A ⊆ F)
    (atlas : Atlas n A o) (marks : ∀ y ∈ Z, Marked F d y)
    (pos : 0 < d) (small : 5*d ≤ n+1) (many : 2*d*(n+1-2*d) < A.card) :
    Z.card-1 ≤ n+1-2*d ∧
      (Z.card-1)*(2*(n+1-2*d)) ≤ deficit n A+(Z.card-1)*(Z.card-1) := by
  have nonempty : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨I,hiI,minLo⟩ := exists_min_image A lo nonempty
  obtain ⟨J,hiJ,maxLo⟩ := exists_max_image A lo nonempty
  obtain ⟨K,hiK,minHi⟩ := exists_min_image A hi nonempty
  obtain ⟨H,hiH,maxHi⟩ := exists_max_image A hi nonempty
  let a := lo I
  let p := lo J
  let q := hi K
  let b := hi H
  have low : 1 ≤ a := ((atlas.line hiI).bounds (atlas.inside hiI)).1
  have high : b ≤ (n:ℤ) := ((atlas.line hiH).bounds (atlas.inside hiH)).2.1
  have ap : a ≤ p := minLo J hiJ
  have pq : p ≤ q := (lo_le (atlas.centre hiJ)).trans (le_hi (atlas.centre hiK))
  have qb : q ≤ b := maxHi K hiK
  have line : ∀ X ∈ A, Line X 1 := fun _ h => atlas.line h
  have pivotL (X : Block) (hx : X ∈ A) : p ∈ X := by
    rw [(atlas.line hx).interval]
    exact mem_Icc.mpr ⟨maxLo X hx,pq.trans (minHi X hx)⟩
  have pivotR (X : Block) (hx : X ∈ A) : q ∈ X := by
    rw [(atlas.line hx).interval]
    exact mem_Icc.mpr ⟨(maxLo X hx).trans pq,minHi X hx⟩
  have full : endpoints A ⊆ Icc a p ×ˢ Icc q b := by
    intro i hi
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨minLo X hx,maxLo X hx⟩,
      mem_Icc.mpr ⟨minHi X hx,maxHi X hx⟩⟩
  have card := card_le_card full
  rw [endpoint_count atlas,card_product] at card
  have arms : (Icc a p).card + (Icc q b).card ≤ n+1 := by
    rw [Int.card_Icc,Int.card_Icc]
    omega
  have leftWidth := wide (by omega : 4*d ≤ n+1) arms card many
  rw [Nat.mul_comm] at card
  have rightWidth := wide (by omega : 4*d ≤ n+1)
    (show (Icc q b).card+(Icc a p).card ≤ n+1 by omega) card many
  rw [Int.card_Icc] at leftWidth rightWidth
  have leftSpan : a + 2*(d:ℤ) ≤ p := by omega
  have rightSpan : q + 2*(d:ℤ) ≤ b := by omega
  let L := Icc (1:ℤ) p
  let R := Icc q (n:ℤ)
  let U := Z.filter (· < p)
  let V := Z.filter (q < ·)
  have base : endpoints A ⊆ L ×ˢ R := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_product.mp (full hi)
    obtain ⟨l,u⟩ := mem_Icc.mp hl
    obtain ⟨r,v⟩ := mem_Icc.mp hr
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨low.trans l,u⟩,mem_Icc.mpr ⟨r,v.trans high⟩⟩
  have bounded (y : ℤ) (hy : y ∈ Z) : 1 ≤ y ∧ y ≤ (n:ℤ) := by
    obtain ⟨S,hs,_,_,_,hz⟩ := marks y hy
    exact mem_board.mp (hb hs (mem_sdiff.mp hz).1)
  have left (x : ℤ) (hx : x ∈ U) : x ∈ L ∧ x+1 ∈ L := by
    obtain ⟨hz,hp⟩ := mem_filter.mp hx
    have := bounded x hz
    exact ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  have right (y : ℤ) (hy : y ∈ V) : y ∈ R ∧ y-1 ∈ R := by
    obtain ⟨hz,hq⟩ := mem_filter.mp hy
    have := bounded y hz
    exact ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  have cut : (endpoints A).card ≤ (L.card-U.card)*(R.card-V.card)+d*(U.card+V.card) := by
    apply HeightCompression.bound base left right pos
    · intro x hx i hi j hj
      obtain ⟨X,hxX,rfl⟩ := mem_image.mp hi
      obtain ⟨Y,hyY,rfl⟩ := mem_image.mp hj
      obtain ⟨hz,side⟩ := mem_filter.mp hx
      obtain ⟨S,hs,one,len,tiny,label⟩ := marks x hz
      exact HeightCrossing.left hf sub line pivotL ⟨I,hiI,rfl⟩ ⟨J,hiJ,rfl⟩
        leftSpan hs one len tiny label side X hxX Y hyY
    intro y hy i hi j hj
    obtain ⟨X,hxX,rfl⟩ := mem_image.mp hi
    obtain ⟨Y,hyY,rfl⟩ := mem_image.mp hj
    obtain ⟨hz,side⟩ := mem_filter.mp hy
    obtain ⟨S,hs,one,len,tiny,label⟩ := marks y hz
    exact HeightCrossing.right hf sub line pivotR ⟨H,hiH,rfl⟩ ⟨K,hiK,rfl⟩
      rightSpan hs one len tiny label side X hxX Y hyY
  rw [endpoint_count atlas] at cut
  have union : Z ⊆ U ∪ V ∪ Icc p q := by
    intro y hy
    by_cases l : y < p
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy,l⟩))
    by_cases r : q < y
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,r⟩))
    exact mem_union_right _ (mem_Icc.mpr (by omega))
  have total := (card_le_card union).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le U V) (Icc p q).card))
  have ul := card_le_card (show U ⊆ L from fun x hx => (left x hx).1)
  have vr := card_le_card (show V ⊆ R from fun y hy => (right y hy).1)
  have dim : L.card+R.card+(Icc p q).card = n+2 := by
    unfold L R
    rw [Int.card_Icc,Int.card_Icc,Int.card_Icc]
    omega
  have mid : 0 < (Icc p q).card := card_pos.mpr ⟨p,mem_Icc.mpr ⟨le_rfl,pq⟩⟩
  exact compressed small (by omega) (by omega) cut many atlas.eq

end
end Conjectures.Erdos272.Middle.LargeHeightSeparator
