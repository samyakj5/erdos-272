module

public import Conjectures.Erdos272.DescentDomain

/-! Primitive marks on an external arm consume actual positions in the occupied set. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n m i j : ℕ} {S T B A W : Block} {F G : Family} {b : Bool}

/-- One selected prime for each extending step. -/
def pick (r : ℕ) := if r%2=0 then 2 else if r%3=0 then 3 else if r%5=0 then 5
  else if r%7=0 then 7 else 11

def debt (t w : ℕ) := ((Icc 1 t).filter fun i => ¬ w.Coprime i).card

def foot (x y : ℤ) (b : Bool) := if b then y else x

def paid (A : Block) (x y : ℤ) (r : ℕ) (b : Bool) :=
  (side A x y b).filter fun z => Nat.gcd (y-x).natAbs (z-foot x y b).natAbs = r

theorem paid_mem (_hxy : x < y) (hr : 0 < r) (hd : r ∣ (y-x).natAbs)
    (hi : 0 < i) (hi' : ((y-x).natAbs/r).Coprime i) (hz : mark x y (r*i) b ∈ A) :
    mark x y (r*i) b ∈ paid A x y r b := by
  have he : (mark x y (r*i) b-foot x y b).natAbs = r*i := by
    cases b <;> simp only [mark,foot,Bool.false_eq_true,↓reduceIte] <;> omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hz,?_⟩,?_⟩
  · have := Nat.mul_pos hr hi
    cases b <;> simp only [mark,Bool.false_eq_true,↓reduceIte] <;> omega
  rw [he]
  conv => lhs; arg 1; rw [← Nat.mul_div_cancel' hd]
  rw [Nat.gcd_mul_left,hi'.gcd_eq_one,mul_one]

theorem cover_marks (hxy : x < y) (hr : 0 < r) (hd : r ∣ (y-x).natAbs)
    (hm : m ≤ t) (ha : ∀ i ∈ Icc 1 m, mark x y (r*i) b ∈ A) :
    m ≤ debt t ((y-x).natAbs/r)+(paid A x y r b).card := by
  let P := fun i : ℕ => ((y-x).natAbs/r).Coprime i
  have hc : ((Icc 1 m).filter P).card ≤ (paid A x y r b).card := by
    apply count_inj (fun i => mark x y (r*i) b)
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      exact paid_mem hxy hr hd (mem_Icc.mp hi).1 hp (ha i hi)
    intro i _ j _ he
    exact Nat.mul_left_cancel hr (mark_inj _ _ _ he)
  have hh : ((Icc 1 m).filter fun i => ¬ P i).card ≤ debt t ((y-x).natAbs/r) :=
    card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl hm))
  have hu := card_filter_add_card_filter_not (s:=Icc 1 m) P
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hu
  omega

theorem mark_before (hs : S ∈ G) (_hxy : x < y) (ht : Touch S x y (mark x y (r*j) b) r)
    (hi : i ≤ j) :
    mark x y (r*i) b ∈ occupied G x y := by
  obtain ⟨P,hP,L,xP,yP,zP⟩ := ht
  have hw := Nat.mul_le_mul_left r hi
  have hz : mark x y (r*i) b ∈ P := by
    cases b
    · simp only [mark,Bool.false_eq_true,↓reduceIte] at zP ⊢
      have hd := Int.natCast_dvd_natCast.mpr (dvd_mul_right r i)
      have hv := Int.natCast_dvd_natCast.mpr (dvd_mul_right r j)
      apply L.fills zP xP (by omega) (by omega)
      simpa using dvd_sub hv hd
    · simp only [mark,↓reduceIte] at zP ⊢
      apply L.fills yP zP (by omega) (by omega)
      rw [add_sub_cancel_left]
      exact Int.natCast_dvd_natCast.mpr (dvd_mul_right r i)
  exact mem_biUnion.mpr ⟨S,hs,mem_filter.mpr ⟨hP hz,P,hP,L.ap,xP,yP,hz⟩⟩

theorem charge_arm (hs : S ∈ G) (hxy : x < y) (hr : 0 < r) (hd : r ∣ (y-x).natAbs)
    (hm : W.card ≤ t) (ha : ∀ z ∈ W, z ∈ arm n x y r b ∧ Touch S x y z r) :
    W.card ≤ debt t ((y-x).natAbs/r)+(paid (occupied G x y) x y r b).card := by
  apply cover_marks hxy hr hd hm
  intro i hi
  by_contra hv
  have hw : W ⊆ (Icc 1 (i-1)).image (fun j => mark x y (r*j) b) := by
    intro z hz
    obtain ⟨ha,ht⟩ := ha z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have hlt : j < i := lt_of_not_ge (fun h => hv (mark_before hs hxy ht h))
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp hj).1,by omega⟩,rfl⟩
  have hh := (card_le_card hw).trans card_image_le
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  have := mem_Icc.mp hi
  omega

end PairRay.DescentArm
end
end Conjectures.Erdos272
