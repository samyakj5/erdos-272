module

public import LeanNext.ADDoubleFive

/-! paper/tex/pairs.tex, Lemma lem:pairs-graph and Proposition
prop:pairs-long. With an ordinary avoiding interval use the
interval estimate on the first cross class and the specified
two-anchor price on the other three classes. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointCross
open Finset WorstPoint CoverGraph ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {n M : ℕ} {F : Family} {W Y I : Block} {c u : ℤ}

theorem cross (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 5 ≤ W.card) (hn : 80 ≤ n) (hu : n ≤ 93)
    (price : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
    (hi : I ∈ visitors F c 1) :
    (avoidRows F c).card ≤ 3*M-2 ∨
    (avoidRows F c).card ≤ 3*M-4 + (n-I.card) + 24 := by
  by_cases few : (avoidRows F c).card ≤ 3*M-2
  · exact Or.inl few
  right
  have g := graph w r hk (by omega)
  have cv := crooked_covers w
  have ma := g.matching cv price (by omega) (lt_of_not_ge few)
  obtain ⟨step,miss⟩ := mem_avoids.mp hi
  have off := mem_avoids.mpr ⟨step_sub (F := F) Subset.rfl 1 step,miss⟩
  have size := w.lower I off
  have long : ADDoubleFive.Long F n (n-I.card+1) I :=
    ⟨mem_filter.mpr ⟨step,by omega⟩,by omega⟩
  obtain ⟨a,b,z,t,ab,zt,az,at',bz,bt,ha,hz⟩ :=
    ADLowerFive.orient g (ADDoubleFive.separate g ma) (avoider_cover w off)
  let U := avoidRows F c
  let A := rows U a z ∅
  let D := rows U a t {z}
  let H := rows U b z {a}
  let K := rows U b t {a,z}
  have ha' : A.card ≤ n-I.card+1+23 := ADDoubleFive.cross w hn hu ⟨I,long,ha,hz⟩ az ∅
  have hd : D.card ≤ M-1 := price.one at' (g.left zt) az (g.ne zt).symm
  have hh : H.card ≤ M-1 := price.one bz (g.left ab) (g.ne ab).symm az.symm
  have hK : K.card ≤ M-2 := price.two bt (g.left ab) (g.left zt) az
    (g.ne ab).symm bz at'.symm (g.ne zt).symm
  have sub : U ⊆ (A ∪ D) ∪ (H ∪ K) := by
    intro S hs
    apply mem_union.mpr
    by_cases sa : a ∈ S
    · left
      apply mem_union.mpr
      by_cases sz : z ∈ S
      · exact Or.inl (by simp [A,rows,hs,sa,sz])
      have st := (cv S hs zt).resolve_left sz
      exact Or.inr (by simp [D,rows,hs,sa,st,sz])
    right
    have sb := (cv S hs ab).resolve_left sa
    apply mem_union.mpr
    by_cases sz : z ∈ S
    · exact Or.inl (by simp [H,rows,hs,sb,sz,sa])
    have st := (cv S hs zt).resolve_left sz
    exact Or.inr (by simp [K,rows,hs,sb,st,sa,sz])
  have h₁ := (card_le_card sub).trans (card_union_le (A ∪ D) (H ∪ K))
  have h₂ := card_union_le A D
  have h₃ := card_union_le H K
  change U.card ≤ _
  omega

end
end Conjectures.Erdos272.Middle.ADJointCross
