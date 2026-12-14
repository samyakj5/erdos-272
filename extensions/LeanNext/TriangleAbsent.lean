module

public import LeanNext.TriangleGrid

/-! The absent-interval branch of Proposition prop:pairs-pre in
pairs.tex. Every ordinary interval covering two of the three vertices
contains the middle vertex. We may therefore add all the missing long
intervals to the ordinary subfamily alone and apply both bounds there. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TriangleAbsent
open Finset
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {n m : ℕ} {x y z a b : ℤ} {S : Block}

/-- The four possible numbers of deletions from the left end.
The arguments l and r are the available margins of the prescribed pair. -/
def cuts (l r : ℕ) : ℕ :=
  min 4 (1+r) + (if 1 ≤ l then min 3 (1+r) else 0) +
    (if 2 ≤ l then min 2 (1+r) else 0) + (if 3 ≤ l then 1 else 0)

def longCount (n : ℕ) (a b : ℤ) : ℕ :=
  cuts (a-1).toNat ((n:ℤ)-b).toNat

def width (l r i : ℕ) : ℕ := if i ≤ l then min (4-i) (1+r) else 0

theorem width_sum (l r : ℕ) : (∑ i ∈ range 4, width l r i) = cuts l r := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  have last : width l r 3 = (if 3 ≤ l then 1 else 0) := by
    unfold width
    rw [min_eq_left (show 4-3 ≤ 1+r by omega)]
  have first : width l r 0 = min 4 (1+r) := by
    unfold width
    rw [ite_eq_left (Nat.zero_le l)]
  rw [last,first]
  rfl

def codes (n : ℕ) (a b : ℤ) :=
  (range 4).sigma fun i => range (width (a-1).toNat ((n:ℤ)-b).toNat i)

def block (n : ℕ) (p : Σ _ : ℕ, ℕ) : Block :=
  Icc ((p.1:ℤ)+1) ((n:ℤ)-p.2)

def intervals (n : ℕ) (a b : ℤ) : Family := (codes n a b).image (block n)

theorem code_bounds {p : Σ _ : ℕ, ℕ} (ha : 1 ≤ a) (hb : b ≤ (n:ℤ))
    (hp : p ∈ codes n a b) :
    p.1+p.2 ≤ 3 ∧ (p.1:ℤ)+1 ≤ a ∧ b ≤ (n:ℤ)-p.2 := by
  obtain ⟨hi,hj⟩ := mem_sigma.mp hp
  have h₁ := mem_range.mp hi
  have h₂ := mem_range.mp hj
  unfold width at h₂
  split at h₂ <;> omega

theorem code_inj (ha : 1 ≤ a) (hb : b ≤ (n:ℤ)) (hn : 4 ≤ n) :
    Set.InjOn (block n) ↑(codes n a b) := by
  have grow (i j s t : ℕ) (size : i+j ≤ 3)
      (eq : block n ⟨i,j⟩ = block n ⟨s,t⟩) : s ≤ i ∧ t ≤ j := by
    have h : (i:ℤ)+1 ≤ (n:ℤ)-j := by omega
    have left : (i:ℤ)+1 ∈ block n ⟨i,j⟩ := mem_Icc.mpr ⟨le_rfl,h⟩
    have right : (n:ℤ)-j ∈ block n ⟨i,j⟩ := mem_Icc.mpr ⟨h,le_rfl⟩
    rw [eq] at left right
    have h₁ : (s:ℤ)+1 ≤ (i:ℤ)+1 := (mem_Icc.mp left).1
    have h₂ : (n:ℤ)-j ≤ (n:ℤ)-t := (mem_Icc.mp right).2
    omega
  rintro ⟨i,j⟩ hp ⟨s,t⟩ hq eq
  have h₁ := grow i j s t (code_bounds ha hb hp).1 eq
  have h₂ := grow s t i j (code_bounds ha hb hq).1 eq.symm
  obtain ⟨rfl,rfl⟩ : i = s ∧ j = t := by omega
  rfl

theorem intervals_card (ha : 1 ≤ a) (hb : b ≤ (n:ℤ)) (hn : 4 ≤ n) :
    (intervals n a b).card = longCount n a b := by
  rw [intervals,card_image_iff.mpr (code_inj ha hb hn),codes,card_sigma]
  simp only [card_range]
  exact width_sum _ _

theorem intervals_spec (ha : 1 ≤ a) (hb : b ≤ (n:ℤ)) (ab : a ≤ b)
    (hs : S ∈ intervals n a b) :
    S ⊆ board n ∧ Line S 1 ∧ n-3 ≤ S.card ∧ a ∈ S ∧ b ∈ S := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
  obtain ⟨size,left,right⟩ := code_bounds ha hb hp
  have w := left.trans (ab.trans right)
  refine ⟨?_,ap_Icc w,?_,mem_Icc.mpr ⟨left,ab.trans right⟩,mem_Icc.mpr ⟨left.trans ab,right⟩⟩
  · intro u hu
    obtain ⟨lo,hi⟩ := mem_Icc.mp hu
    exact mem_board.mpr (by omega)
  rw [block,Int.card_Icc]
  omega

/-- Adjoin any missing ordinary intervals that contain at least two
triangle vertices. The union with just the ordinary part remains good,
since every one of its intervals contains the middle vertex. -/
theorem enlarged (hb : Inside (m+1) F) (ht : PairShape.Triangle F (m+1) x y z)
    (inside : Inside (m+1) G)
    (lines : ∀ S ∈ G, Line S 1 ∧ 3 ≤ S.card)
    (cover : ∀ S ∈ G, (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S))
    (absent : ∀ S ∈ G, S ∉ F) :
    (byStep (regular F) 1).card + G.card ≤ TriangleGrid.cost (m+1) 1 x y z := by
  let A := byStep (regular F) 1
  let R := A ∪ G
  have sub : A ⊆ F := (byStep_sub _ _).trans (regular_sub _)
  have ib : Inside (m+1) R := by
    intro S hs
    rcases mem_union.mp hs with h | h
    · exact hb (sub h)
    exact inside h
  have rows (S : Block) (hs : S ∈ R) : Line S 1 ∧ 3 ≤ S.card := by
    rcases mem_union.mp hs with h | h
    · exact ⟨byStep_line (F := F) Subset.rfl h,
        (mem_regular.mp (byStep_sub _ _ h)).2.2⟩
    exact lines S h
  have hits (S : Block) (hs : S ∈ R) :
      (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S) := by
    rcases mem_union.mp hs with h | h
    · exact ht.cover S (sub h)
    exact cover S h
  have star : Star R y := by
    intro S hs
    rcases hits S hs with h | h | h
    · exact h.2
    · exact (rows S hs).1.fills h.1 h.2 ht.lt_xy.le ht.lt_yz.le (by simp)
    exact h.1
  have good : Good R := by
    intro S hs T ht' _
    exact (rows S hs).1.ap.inter (rows T ht').1.ap
      ⟨y,mem_inter.mpr ⟨star hs,star ht'⟩⟩
  have keep : R ⊆ byStep (regular R) 1 := by
    intro S hs
    obtain ⟨line,sz⟩ := rows S hs
    exact mem_byStep.mpr ⟨mem_regular.mpr ⟨hs,line.ap,sz⟩,line.step_eq (by omega)⟩
  have dis : Disjoint A G := disjoint_left.mpr fun S ha hg => absent S hg (sub ha)
  rw [← card_union_of_disjoint dis,TriangleGrid.cost,Nat.add_sub_cancel]
  exact le_min ((card_le_card keep).trans (TriangleCost.step_bound good ib (by decide)))
    (TriangleGrid.count ib (by decide) (mem_board.mp ht.x_mem).1 (mem_board.mp ht.z_mem).2
      ht.lt_xy ht.lt_yz rows hits)

/-- A saving on just the ordinary step survives the sum over all steps. -/
theorem deduct (hf : Good F) (hb : Inside (m+1) F) (ht : PairShape.Triangle F (m+1) x y z)
    (hm : 2 ≤ m) {q : ℕ}
    (saving : (byStep (regular F) 1).card + q ≤ TriangleGrid.cost (m+1) 1 x y z) :
    F.card + q ≤ (∑ d ∈ Icc 1 (m/2), TriangleGrid.cost (m+1) d x y z) + 3*m := by
  have each (d : ℕ) (hd : d ∈ Icc 1 (m/2)) :
      (byStep (regular F) d).card + (if d = 1 then q else 0) ≤
        TriangleGrid.cost (m+1) d x y z := by
    split
    · rename_i eq
      subst d
      exact saving
    rw [add_zero]
    exact TriangleGrid.step_cost hf hb ht (mem_Icc.mp hd).1
  have h1 : 1 ∈ Icc 1 (m/2) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have h := sum_le_sum each
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left h1,← RegularEstimate.truncate hf hb] at h
  have nonreg := TriangleCost.nonregular_of_cover hf hb ht.lt_xy.ne
    (ht.lt_xy.trans ht.lt_yz).ne ht.lt_yz.ne ht.cover
  rw [Nat.add_sub_cancel] at nonreg
  omega

/-- Both ordinary bounds lose the full number of encoded intervals.
The adjacent pair may be chosen by either convention in case of a tie. -/
theorem absent_bound (hf : Good F) (hb : Inside (m+1) F)
    (ht : PairShape.Triangle F (m+1) x y z) (hm : 21 ≤ m)
    (pair : (a = x ∧ b = y) ∨ (a = y ∧ b = z))
    (absent : ¬ ∃ S ∈ F, Line S 1 ∧ m+1-3 ≤ S.card ∧ a ∈ S ∧ b ∈ S) :
    F.card + longCount (m+1) a b ≤
      (∑ d ∈ Icc 1 (m/2), TriangleGrid.cost (m+1) d x y z) + 3*m := by
  have loc : 1 ≤ a ∧ b ≤ ((m+1:ℕ):ℤ) ∧ a ≤ b := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(mem_board.mp ht.x_mem).1,(mem_board.mp ht.y_mem).2,ht.lt_xy.le⟩
    exact ⟨(mem_board.mp ht.y_mem).1,(mem_board.mp ht.z_mem).2,ht.lt_yz.le⟩
  obtain ⟨ha,hb',ab⟩ := loc
  let G := intervals (m+1) a b
  have spec (S : Block) (hs : S ∈ G) := intervals_spec ha hb' ab hs
  have inside : Inside (m+1) G := fun _ hs => (spec _ hs).1
  have lines (S : Block) (hs : S ∈ G) : Line S 1 ∧ 3 ≤ S.card := by
    obtain ⟨_,line,size,_⟩ := spec S hs
    exact ⟨line,by omega⟩
  have cover (S : Block) (hs : S ∈ G) :
      (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S) := by
    have hit := (spec S hs).2.2.2
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl hit
    exact Or.inr (Or.inr hit)
  have miss (S : Block) (hs : S ∈ G) : S ∉ F :=
    fun h => absent ⟨S,h,(spec S hs).2⟩
  have saving := enlarged hb ht inside lines cover miss
  have eq : G.card = longCount (m+1) a b := intervals_card ha hb' (by omega)
  rw [eq] at saving
  exact deduct hf hb ht (by omega) saving

end
end Conjectures.Erdos272.Middle.TriangleAbsent
