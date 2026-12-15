module

public import LeanNext.FixedBridge15Grid

/-!
The two integral labels at size fifteen, Section lg:local of large.tex.
An unconditional primitive-pair floor covers short gaps. If neither
label lies within eleven lattice units of the core the two endpoints
are the only potential loss for each label.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge15Integral
open Finset TriplePrice ReserveGrid
open StarIntervalTable (fastSame fastRect scan scan_sound)
open HeightSixteenLabels (Broad)
open scoped Classical
noncomputable section

variable {X P : Block} {y z : ℤ} {d x : ℕ}

set_option maxHeartbeats 4000000 in
private theorem thirteen : scan (fun i => decide (45 ≤ fastSame i 13)) 286 = true :=
  by decide +kernel

theorem primitive (room : x+13 ≤ 298) : 45 ≤ StarInterval.same x 13 := by
  have entry : 45 ≤ fastSame x 13 :=
    of_decide_eq_true (scan_sound thirteen (show x < 286 by omega))
  have a : x ≤ 574 := by omega
  have b : x+13 ≤ 574 := by omega
  rw [fastSame,fastRect,Plane.verified Plane.checked b b,Plane.verified Plane.checked a a,
    Plane.verified Plane.checked a b,Plane.verified Plane.checked b a] at entry
  exact entry

private theorem single (hp : Longest X P) (lp : Line P d) (size : P.card=13)
    (boardX : X ⊆ board 299) (grid : ∀ z ∈ X, (d:ℤ) ∣ z-lo P)
    (hy : y ∈ X) (out : y ∉ P) :
    (if Broad 11 X then 45 else 77) ≤ (LargeHeightTwo.marks X P y).card := by
  split
  · obtain ⟨i,hi,pay⟩ := HeightOnGrid.lower_of_onGrid hp lp boardX hy out (grid y hy) (by omega)
    rw [size] at hi pay
    exact (primitive hi).trans pay
  next miss =>
    refine FixedBridge15Grid.far hp lp size hy out (grid y hy) ?_ ?_
    · intro w hw _ _ close
      exact miss ⟨P,w,d,hp,lp,by omega,grid,hw,close⟩
    intro a ha _ _ no _
    exact (no (grid a ha)).elim

theorem bound (hp : Longest X P) (lp : Line P d) (size : P.card=13)
    (two : X.card = P.card+2) (boardX : X ⊆ board 299)
    (grid : ∀ z ∈ X, (d:ℤ) ∣ z-lo P) :
    154 ≤ (privateSet X).card + (if Broad 11 X then 64 else 0) := by
  have count : (X \ P).card = 2 := by rw [card_sdiff_of_subset hp.sub]; omega
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp count
  obtain ⟨ux,up⟩ := mem_sdiff.mp (show u ∈ X \ P by rw [eq]; simp)
  obtain ⟨vx,vp⟩ := mem_sdiff.mp (show v ∈ X \ P by rw [eq]; simp)
  have dis : Disjoint (LargeHeightTwo.marks X P u) (LargeHeightTwo.marks X P v) := by
    apply disjoint_left.mpr
    intro T hu hv
    exact up ((mem_insert.mp ((mem_filter.mp hv).2.2 (mem_filter.mp hu).2.1)).resolve_left ne)
  have sub : LargeHeightTwo.marks X P u ∪ LargeHeightTwo.marks X P v ⊆ privateSet X :=
    union_subset (filter_subset ..) (filter_subset ..)
  have both := card_le_card sub
  rw [card_union_of_disjoint dis] at both
  have left := single hp lp size boardX grid ux up
  have right := single hp lp size boardX grid vx vp
  split_ifs at * <;> omega

end
end Conjectures.Erdos272.Middle.FixedBridge15Integral
