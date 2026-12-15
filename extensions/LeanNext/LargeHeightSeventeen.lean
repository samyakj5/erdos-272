module

public import LeanNext.LargeHeightTwo
public import LeanNext.HeightSeventeenGrid
public import LeanNext.HeightSeventeenLabels
public import LeanNext.GramBridge

/-!
Proposition lg:high of paper/tex/large.tex. On seventeen points,
two omissions suffice for price 144 except when both labels are on
the core grid and one is at the first possible gap. Each exception
loses at most twenty units, and all of them use the one common
residue for each step.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightSeventeen
open Finset TriplePrice ReserveGrid
open HeightSeventeenLabels (Near)
open StarIntervalTable (fastSame fastRect scan scan_sound)
open scoped BigOperators Classical
noncomputable section

variable {X P : Block} {y : ℤ} {x : ℕ}

set_option maxHeartbeats 4000000 in
private theorem fifteen : scan (fun i => decide (62 ≤ fastSame i 15)) 284 = true :=
  by decide +kernel

theorem primitive (room : x+15 ≤ 298) : 62 ≤ StarInterval.same x 15 := by
  have entry : 62 ≤ fastSame x 15 :=
    of_decide_eq_true (scan_sound fifteen (show x < 284 by omega))
  have a : x ≤ 574 := by omega
  have b : x+15 ≤ 574 := by omega
  rw [fastSame,fastRect,Plane.verified Plane.checked b b,Plane.verified Plane.checked a a,
    Plane.verified Plane.checked a b,Plane.verified Plane.checked b a] at entry
  exact entry

private theorem one (hp : Longest X P) (two : X.card = P.card+2)
    (boardX : X ⊆ board 299) (size : P.card = 15) (hy : y ∈ X) (out : y ∉ P) :
    62 ≤ (LargeHeightTwo.marks X P y).card ∧
    ((LargeHeightTwo.marks X P y).card < 83 → (step P:ℤ) ∣ y-lo P) := by
  by_cases g : (step P : ℤ) ∣ y-lo P
  · obtain ⟨i,hi,pay⟩ := HeightOnGrid.lower hp hp.ap.line boardX hy out g size.ge
    rw [size] at hi pay
    exact ⟨(primitive hi).trans pay,fun _ => g⟩
  have pay := HeightOffGrid.lower_twice hp hp.ap.line two hy out g
  rw [size,show Nat.choose 15 2 = 105 by decide] at pay
  unfold LargeHeightTwo.marks
  constructor
  · omega
  intro small
  omega

theorem pair (hp : Longest X P) (two : X.card = P.card+2)
    (boardX : X ⊆ board 299) (size : P.card = 15) :
    144 ≤ (privateSet X).card + (if Near X then 20 else 0) := by
  have diff : (X \ P).card = 2 := by rw [card_sdiff_of_subset hp.sub]; omega
  obtain ⟨y,z,ne,eq⟩ := card_eq_two.mp diff
  have hy : y ∈ X \ P := by rw [eq]; simp
  have hz : z ∈ X \ P := by rw [eq]; simp
  obtain ⟨yx,yp⟩ := mem_sdiff.mp hy
  obtain ⟨zx,zp⟩ := mem_sdiff.mp hz
  have dis : Disjoint (LargeHeightTwo.marks X P y) (LargeHeightTwo.marks X P z) := by
    apply disjoint_left.mpr
    intro T ht hu
    have yin := (mem_filter.mp ht).2.1
    have sub := (mem_filter.mp hu).2.2
    exact yp ((mem_insert.mp (sub yin)).resolve_left ne)
  have sub : LargeHeightTwo.marks X P y ∪ LargeHeightTwo.marks X P z ⊆ privateSet X :=
    union_subset (filter_subset ..) (filter_subset ..)
  have both := card_le_card sub
  rw [card_union_of_disjoint dis] at both
  obtain ⟨pay,dvy⟩ := one hp two boardX size yx yp
  obtain ⟨bill,dvz⟩ := one hp two boardX size zx zp
  split
  · omega
  next miss =>
    by_contra! short
    have gy := dvy (by omega)
    have gz := dvz (by omega)
    have lp := hp.ap.line
    have grid (v : ℤ) (hv : v ∈ X) : (step P:ℤ) ∣ v-lo P := by
      by_cases inside : v ∈ P
      · exact lp.divides (lo_mem lp.ne) inside
      have out : v ∈ X \ P := mem_sdiff.mpr ⟨hv,inside⟩
      rw [eq,mem_insert,mem_singleton] at out
      rcases out with rfl|rfl <;> assumption
    have gap (v : ℤ) (hv : v ∈ X) (out : v ∉ P) :
        lo P ≠ v + 2*(step P:ℤ) ∧ hi P ≠ v - 2*(step P:ℤ) := by
      constructor
      · exact fun he => miss ⟨P,v,step P,hp,lp,size,grid,hv,out,.inl he⟩
      exact fun he => miss ⟨P,v,step P,hp,lp,size,grid,hv,out,.inr he⟩
    have a : 73 ≤ (LargeHeightTwo.marks X P y).card :=
      HeightSeventeenGrid.lower73 hp lp size grid gap yx yp
    have b : 73 ≤ (LargeHeightTwo.marks X P z).card :=
      HeightSeventeenGrid.lower73 hp lp size grid gap zx zp
    omega

theorem sharp (hp : Longest X P) (gap : P.card+2 ≤ X.card)
    (boardX : X ⊆ board 299) (size : 17 ≤ X.card) :
    144 ≤ (privateSet X).card + (if Near X then 20 else 0) := by
  by_cases large : 18 ≤ X.card
  · exact (LargeHeightTwo.beyond hp gap boardX large).trans (Nat.le_add_right ..)
  by_cases two : X.card = P.card+2
  · exact pair hp two boardX (by omega)
  exact (GramBridge.seventeen hp (by omega) (by omega)).trans (Nat.le_add_right ..)

theorem beyond (hp : Longest X P) (gap : P.card+2 ≤ X.card)
    (boardX : X ⊆ board 299) (size : 17 ≤ X.card) :
    144 ≤ (privateSet X).card + (if Near X then 24 else 0) := by
  have := sharp hp gap boardX size
  split_ifs at * <;> omega

end
end Conjectures.Erdos272.Middle.LargeHeightSeventeen
