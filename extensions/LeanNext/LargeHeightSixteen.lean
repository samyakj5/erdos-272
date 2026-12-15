module

public import LeanNext.LargeHeightTwo
public import LeanNext.HeightSixteenGrid
public import LeanNext.HeightSixteenLabels
public import LeanNext.HeightSixteenMixed
public import LeanNext.HeightSixteenOffGrid

/-!
Proposition lg:high, paper/tex/large.tex, and the two-label case in
paper/tex/large-tables.tex, lines 1047–1144. A row of size sixteen
has price 144 at two omissions unless both labels lie on the grid
and one has distance two or three from the core. In the mixed
case we count every private triple through the sole off-grid
label, then use primitive pairs through the integral label.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightSixteen
open Finset TriplePrice ReserveGrid
open HeightSixteenLabels (GapNearAt)
open StarIntervalTable (fastSame fastRect scan scan_sound)
open scoped Classical
noncomputable section

variable {X P : Block} {y z : ℤ} {x d : ℕ}

set_option maxHeartbeats 4000000 in
private theorem fourteen : scan (fun i => decide (55 ≤ fastSame i 14)) 285 = true :=
  by decide +kernel

theorem primitive (room : x+14 ≤ 298) : 55 ≤ StarInterval.same x 14 := by
  have entry : 55 ≤ fastSame x 14 :=
    of_decide_eq_true (scan_sound fourteen (show x < 285 by omega))
  have a : x ≤ 574 := by omega
  have b : x+14 ≤ 574 := by omega
  rw [fastSame,fastRect,Plane.verified Plane.checked b b,Plane.verified Plane.checked a a,
    Plane.verified Plane.checked a b,Plane.verified Plane.checked b a] at entry
  exact entry

private theorem onGrid (hp : Longest X P) (lp : Line P d)
    (size : P.card = 14) (boardX : X ⊆ board 299)
    (hy : y ∈ X) (out : y ∉ P) (g : (d:ℤ) ∣ y-lo P) :
    55 ≤ (LargeHeightTwo.marks X P y).card := by
  obtain ⟨i,hi,pay⟩ := HeightOnGrid.lower_of_onGrid hp lp boardX hy out g (by omega)
  rw [size] at hi pay
  exact (primitive hi).trans pay

private theorem mixed (hp : Longest X P) (lp : Line P d)
    (two : X.card = P.card+2) (size : P.card = 14) (boardX : X ⊆ board 299)
    (eq : X \ P = {y,z}) (ne : y ≠ z) (off : ¬ (d:ℤ) ∣ y-lo P)
    (g : (d:ℤ) ∣ z-lo P) : 153 ≤ (privateSet X).card := by
  obtain ⟨yx,yp⟩ := mem_sdiff.mp (show y ∈ X \ P by rw [eq]; simp)
  obtain ⟨zx,zp⟩ := mem_sdiff.mp (show z ∈ X \ P by rw [eq]; simp)
  have rest (w : ℤ) (hw : w ∈ X) (miss : w ≠ y) : (d:ℤ) ∣ w-lo P := by
    by_cases inside : w ∈ P
    · exact lp.divides (lo_mem lp.ne) inside
    have h : w ∈ X \ P := mem_sdiff.mpr ⟨hw,inside⟩
    rw [eq,mem_insert,mem_singleton] at h
    rwa [h.resolve_left miss]
  let A := (privateSet X).filter fun T => y ∈ T
  have dis : Disjoint A (LargeHeightTwo.marks X P z) := by
    apply disjoint_left.mpr
    intro T ht hu
    have yin := (mem_filter.mp ht).2
    have sub := (mem_filter.mp hu).2.2
    exact yp ((mem_insert.mp (sub yin)).resolve_left ne)
  have sub : A ∪ LargeHeightTwo.marks X P z ⊆ privateSet X :=
    union_subset (filter_subset ..) (filter_subset ..)
  have both := card_le_card sub
  rw [card_union_of_disjoint dis] at both
  have a : 98 ≤ A.card := HeightSixteenMixed.lower hp lp two size yx yp off rest
  have b := onGrid hp lp size boardX zx zp g
  omega

/-- The exceptional labels use the same placement allowance at gaps
two and three. The maximum shortfall there is 34. -/
theorem both (hp : Longest X P) (eq : X.card = P.card+2)
    (size : X.card = 16) (boardX : X ⊆ board 299) :
    144 ≤ (privateSet X).card + (if GapNearAt 14 X then 34 else 0) := by
  have sz : P.card = 14 := by omega
  have diff : (X \ P).card = 2 := by rw [card_sdiff_of_subset hp.sub]; omega
  obtain ⟨y,z,ne,extra⟩ := card_eq_two.mp diff
  obtain ⟨yx,yp⟩ := mem_sdiff.mp (show y ∈ X \ P by rw [extra]; simp)
  obtain ⟨zx,zp⟩ := mem_sdiff.mp (show z ∈ X \ P by rw [extra]; simp)
  have dis : Disjoint (LargeHeightTwo.marks X P y) (LargeHeightTwo.marks X P z) := by
    apply disjoint_left.mpr
    intro T ht hu
    have yin := (mem_filter.mp ht).2.1
    have sub := (mem_filter.mp hu).2.2
    exact yp ((mem_insert.mp (sub yin)).resolve_left ne)
  have sub : LargeHeightTwo.marks X P y ∪ LargeHeightTwo.marks X P z ⊆ privateSet X :=
    union_subset (filter_subset ..) (filter_subset ..)
  have add := card_le_card sub
  rw [card_union_of_disjoint dis] at add
  have lp := hp.ap.line
  by_cases gy : (step P:ℤ) ∣ y-lo P
  · by_cases gz : (step P:ℤ) ∣ z-lo P
    · split
      · have a := onGrid hp lp sz boardX yx yp gy
        have b := onGrid hp lp sz boardX zx zp gz
        omega
      next miss =>
        have grid (w : ℤ) (hw : w ∈ X) : (step P:ℤ) ∣ w-lo P := by
          by_cases inside : w ∈ P
          · exact lp.divides (lo_mem lp.ne) inside
          have o : w ∈ X \ P := mem_sdiff.mpr ⟨hw,inside⟩
          rw [extra,mem_insert,mem_singleton] at o
          rcases o with rfl|rfl <;> assumption
        have gap (w : ℤ) (hw : w ∈ X) (out : w ∉ P) :
            (lo P ≠ w + 2*(step P:ℤ) ∧ lo P ≠ w + 3*(step P:ℤ)) ∧
            (hi P ≠ w - 2*(step P:ℤ) ∧ hi P ≠ w - 3*(step P:ℤ)) := by
          exact ⟨⟨fun he => miss ⟨P,w,step P,hp,lp,sz,grid,hw,out,.inl (.inl he)⟩,
            fun he => miss ⟨P,w,step P,hp,lp,sz,grid,hw,out,.inl (.inr he)⟩⟩,
            fun he => miss ⟨P,w,step P,hp,lp,sz,grid,hw,out,.inr (.inl he)⟩,
            fun he => miss ⟨P,w,step P,hp,lp,sz,grid,hw,out,.inr (.inr he)⟩⟩
        have a : 72 ≤ (LargeHeightTwo.marks X P y).card :=
          HeightSixteenGrid.lower72 hp lp sz grid gap yx yp
        have b : 72 ≤ (LargeHeightTwo.marks X P z).card :=
          HeightSixteenGrid.lower72 hp lp sz grid gap zx zp
        omega
    have rev : X \ P = {z,y} := extra.trans (Finset.pair_comm y z)
    have := mixed hp lp eq sz boardX rev ne.symm gz gy
    omega
  by_cases gz : (step P:ℤ) ∣ z-lo P
  · have := mixed hp lp eq sz boardX extra ne gy gz
    omega
  have a : 72 ≤ (LargeHeightTwo.marks X P y).card :=
    HeightSixteenOffGrid.lower hp lp eq sz yx yp gy
  have b : 72 ≤ (LargeHeightTwo.marks X P z).card :=
    HeightSixteenOffGrid.lower hp lp eq sz zx zp gz
  omega

end
end Conjectures.Erdos272.Middle.LargeHeightSixteen
