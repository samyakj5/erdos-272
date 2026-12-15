module

public import LeanNext.FixedBridge15Integral
public import LeanNext.HeightFifteenIntegral
public import LeanNext.HeightFifteenOffGrid
public import LeanNext.HeightFifteenHalfLabel

/-!
Section lg:local, the two-label price at size fifteen. The mixed
case partitions the counted triples by inclusion of the unique
off-grid point. The only discount for that case requires both a
half-integral point and an integral exterior point of gap at most eleven.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge15Two
open Finset TriplePrice
open HeightSixteenLabels (Broad)
open HeightFifteenHalfLabel (Half)
open scoped Classical
noncomputable section

variable {X P : Block} {d : ℕ} {y z : ℤ}

private theorem gap (hp : Longest X P) (lp : Line P d) (size : P.card=13)
    (eq : X \ P = {y,z}) (gy : (d:ℤ) ∣ y-lo P) (off : ¬(d:ℤ) ∣ z-lo P)
    (miss : ¬ FixedBridge15Grid.Close P d y) :
    77 ≤ (LargeHeightTwo.marks X P y).card := by
  obtain ⟨yx,yp⟩ := mem_sdiff.mp (show y ∈ X \ P by rw [eq]; simp)
  have external (u : ℤ) (hu : u ∈ X) (bad : ¬(d:ℤ) ∣ u-lo P) : u=z := by
    have up : u ∉ P := fun h => bad (lp.divides (lo_mem lp.ne) h)
    have mem := mem_sdiff.mpr ⟨hu,up⟩
    rw [eq,mem_insert,mem_singleton] at mem
    exact mem.resolve_left (fun e => bad (e.symm ▸ gy))
  apply FixedBridge15Grid.far hp lp size yx yp gy
  · intro a ax ap ag
    have mem := mem_sdiff.mpr ⟨ax,ap⟩
    rw [eq,mem_insert,mem_singleton] at mem
    rw [mem.resolve_right (fun e => off (e ▸ ag))]
    exact miss
  exact fun a ax b bx oa ob => (external _ ax oa).trans (external _ bx ob).symm

theorem mixed (hp : Longest X P) (lp : Line P d) (size : P.card=13)
    (two : X.card = P.card+2) (boardX : X ⊆ board 299)
    (eq : X \ P = {y,z}) (gy : (d:ℤ) ∣ y-lo P) (off : ¬(d:ℤ) ∣ z-lo P) :
    (if Half X then 134 else 141) ≤ (privateSet X).card := by
  let A := (privateSet X).filter fun T => z ∈ T
  have zp := (mem_sdiff.mp (show z ∈ X \ P by rw [eq]; simp)).2
  have diff : z ≠ y := fun e => off (e.symm ▸ gy)
  have dis : Disjoint A (LargeHeightTwo.marks X P y) := by
    apply disjoint_left.mpr
    intro T ht hu
    have zin := (mem_filter.mp ht).2
    exact zp ((mem_insert.mp ((mem_filter.mp hu).2.2 zin)).resolve_left diff)
  have sub : A ∪ LargeHeightTwo.marks X P y ⊆ privateSet X :=
    union_subset (filter_subset ..) (filter_subset ..)
  have both := card_le_card sub
  rw [card_union_of_disjoint dis] at both
  have left : (if (d:ℤ) ∣ 2*(z-lo P) then 84 else 91) ≤ A.card :=
    HeightFifteenOffGrid.mixed hp lp size two eq gy off
  have right := HeightFifteenIntegral.mixed hp lp size two boardX eq gy off
  by_cases near : FixedBridge15Grid.Close P d y
  · by_cases half : (d:ℤ) ∣ 2*(z-lo P)
    · have paid : Half X := ⟨P,y,z,d,hp,lp,size,eq,gy,off,half,near⟩
      rw [ite_eq_left half] at left
      rw [ite_eq_left paid]
      omega
    rw [ite_eq_right half] at left
    split <;> omega
  have strong := gap hp lp size eq gy off near
  split_ifs at left ⊢ <;> omega

theorem bound (hp : Longest X P) (lp : Line P d) (size : P.card=13)
    (two : X.card = P.card+2) (boardX : X ⊆ board 299) :
    (if Broad 11 X then 90 else if Half X then 134 else 141) ≤ (privateSet X).card := by
  have count : (X \ P).card = 2 := by rw [card_sdiff_of_subset hp.sub]; omega
  obtain ⟨a,b,_,eq⟩ := card_eq_two.mp count
  have useMixed (pay : (if Half X then 134 else 141) ≤ (privateSet X).card) :
      (if Broad 11 X then 90 else if Half X then 134 else 141) ≤ (privateSet X).card := by
    split
    · split at pay <;> omega
    exact pay
  by_cases ga : (d:ℤ) ∣ a-lo P
  · by_cases gb : (d:ℤ) ∣ b-lo P
    · have grid (u : ℤ) (hu : u ∈ X) : (d:ℤ) ∣ u-lo P := by
        by_cases inside : u ∈ P
        · exact lp.divides (lo_mem lp.ne) inside
        have mem := mem_sdiff.mpr ⟨hu,inside⟩
        rw [eq,mem_insert,mem_singleton] at mem
        rcases mem with rfl|rfl
        · exact ga
        exact gb
      have := FixedBridge15Integral.bound hp lp size two boardX grid
      split_ifs at * <;> omega
    exact useMixed (mixed hp lp size two boardX eq ga gb)
  by_cases gb : (d:ℤ) ∣ b-lo P
  · exact useMixed (mixed hp lp size two boardX (eq.trans (Finset.pair_comm ..)) gb ga)
  have off (u : ℤ) (hu : u ∈ X) (up : u ∉ P) : ¬ (d:ℤ) ∣ u-lo P := by
    have mem := mem_sdiff.mpr ⟨hu,up⟩
    rw [eq,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ga
    exact gb
  have := HeightFifteenOffGrid.bound hp lp size two off
  split_ifs <;> omega

end
end Conjectures.Erdos272.Middle.FixedBridge15Two
