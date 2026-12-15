module

public import LeanNext.LargeHeightFrame

/-!
The prime-grid overlap in Section lg:coverage-bound of paper/tex/large.tex.
One residue class takes at most one d³-th of the ordinary-covered
triples. This bound applies to every subfamily of the covered set.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightOverlap
open Finset LargeHeightFrame
open scoped BigOperators Classical
noncomputable section

variable {T : Block} {A M : Family} {d : ℕ} {x y z a : ℤ} {p : Pair}

def key (T : Block) : Pair := (lo T,hi T)
def bucket (M : Family) (p : Pair) := M.filter (fun T => key T = p)

theorem arrange (size : T.card = 3) :
    ∃ y : ℤ, lo T < y ∧ y < hi T ∧ T = {lo T,y,hi T} := by
  have first := lo_mem (show T.Nonempty from card_pos.mp (by omega))
  have two : (T.erase (lo T)).card = 2 := by rw [card_erase_of_mem first,size]
  obtain ⟨y,z,ne,eq⟩ := card_eq_two.mp two
  have hy := mem_erase.mp (show y ∈ T.erase (lo T) by rw [eq]; simp)
  have hz := mem_erase.mp (show z ∈ T.erase (lo T) by rw [eq]; simp)
  have ly : lo T < y := (lo_le hy.2).lt_of_ne hy.1.symm
  have lz : lo T < z := (lo_le hz.2).lt_of_ne hz.1.symm
  have e : T = {lo T,y,z} := by rw [← eq,insert_erase first]
  rcases lt_or_gt_of_ne ne with h|h
  · have top := (congrArg hi e).trans (endpoints ly h).2
    exact ⟨y,ly,h.trans_eq top.symm,by rw [top]; exact e⟩
  have e' : T = {lo T,z,y} := e.trans (by rw [Finset.pair_comm y z])
  have top := (congrArg hi e').trans (endpoints lz h).2
  exact ⟨z,lz,h.trans_eq top.symm,by rw [top]; exact e'⟩

theorem decode (h : T ∈ bucket M p) (size : T.card = 3) :
    ∃ y : ℤ, p.1 < y ∧ y < p.2 ∧ T = {p.1,y,p.2} := by
  have eq := (mem_filter.mp h).2
  rw [← eq]
  exact arrange size

theorem info (sub : M ⊆ intervals A)
    (res : ∀ T ∈ M, ∀ x ∈ T, (d : ℤ) ∣ x-a) (hp : p ∈ M.image key) :
    (∃ I ∈ A, p.1 ∈ I ∧ p.2 ∈ I) ∧ (d : ℤ) ∣ p.1-a ∧
    (d : ℤ) ∣ p.2-a ∧ 2*(d : ℤ) ≤ p.2-p.1 := by
  obtain ⟨T,ht,eq⟩ := mem_image.mp hp
  obtain ⟨I,hi,member⟩ := mem_biUnion.mp (sub ht)
  obtain ⟨inner,size⟩ := mem_powersetCard.mp member
  obtain ⟨y,l,r,h⟩ := decode (mem_filter.mpr ⟨ht,eq⟩ : T ∈ bucket M p) size
  have left : p.1 ∈ T := by rw [h]; simp
  have right : p.2 ∈ T := by rw [h]; simp
  have middle : y ∈ T := by rw [h]; simp
  have dv := res T ht
  refine ⟨⟨I,hi,inner left,inner right⟩,dv _ left,dv _ right,?_⟩
  have lo := Int.le_of_dvd (by omega : 0 < (y-a)-(p.1-a)) (dvd_sub (dv _ middle) (dv _ left))
  have up := Int.le_of_dvd (by omega : 0 < (p.2-a)-(y-a)) (dvd_sub (dv _ right) (dv _ middle))
  omega

theorem paid (hd : 0 < d) (sub : M ⊆ intervals A)
    (res : ∀ T ∈ M, ∀ x ∈ T, (d : ℤ) ∣ x-a) (hp : p ∈ M.image key) :
    d*d*d*(bucket M p).card ≤ (frame d p.1 p.2).card := by
  obtain ⟨_,left,right,room⟩ := info sub res hp
  obtain ⟨k,span⟩ := dvd_sub right left
  have pos : (0 : ℤ) < d := by omega
  have kpos : 2 ≤ k := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_left (show k ≤ 1 by omega) pos.le
    rw [mul_one] at this
    omega
  let code := fun i : ℕ => ({p.1,p.1+(d : ℤ)*(i+1),p.2} : Block)
  have restrict : bucket M p ⊆ (range (k.toNat-1)).image code := by
    intro T ht
    have hx := (mem_filter.mp ht).1
    obtain ⟨_,_,member⟩ := mem_biUnion.mp (sub hx)
    obtain ⟨y,l,r,eq⟩ := decode ht (mem_powersetCard.mp member).2
    have mid := res T hx y (by rw [eq]; simp)
    obtain ⟨j,hj⟩ := dvd_sub mid left
    have jp : 0 < j := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos pos.le h
      omega
    have jk : j < k := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left h pos.le
      omega
    refine mem_image.mpr ⟨j.toNat-1,mem_range.mpr (by omega),?_⟩
    unfold code
    rw [show ((j.toNat-1 : ℕ) : ℤ)+1 = j by omega,show p.1+(d : ℤ)*j = y by omega]
    exact eq.symm
  have small := (card_le_card restrict).trans card_image_le
  rw [card_range] at small
  have upper := Nat.mul_le_mul_left (d*d*d) (show (bucket M p).card+1 ≤ k.toNat by omega)
  have size := frame_size room
  have dist : (p.2-p.1).toNat = d*k.toNat := by
    have eq : ((d*k.toNat : ℕ) : ℤ) = p.2-p.1 := by
      push_cast
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ k)]
      omega
    omega
  rw [dist,← Nat.mul_assoc] at size
  rw [Nat.mul_add,Nat.mul_one] at upper
  omega

private theorem equal_residue (dv : (d : ℤ) ∣ x-y)
    (l : x < y+d) (r : y < x+d) : x = y := by
  rcases lt_trichotomy x y with lt|eq|gt
  · have := Int.le_of_dvd (by omega : 0 < -(x-y)) (dvd_neg.mpr dv)
    omega
  · exact eq
  have := Int.le_of_dvd (by omega : 0 < x-y) dv
  omega

theorem bound (hd : 0 < d) (straight : ∀ I ∈ A, Line I 1) (sub : M ⊆ intervals A)
    (res : ∀ T ∈ M, ∀ x ∈ T, (d : ℤ) ∣ x-a) :
    d*d*d*M.card ≤ (intervals A).card := by
  have cover : M.card ≤ ∑ p ∈ M.image key, (bucket M p).card := by
    apply count_cover
    intro T ht
    exact ⟨key T,mem_image_of_mem _ ht,mem_filter.mpr ⟨ht,rfl⟩⟩
  have upper := Nat.mul_le_mul_left (d*d*d) cover
  rw [mul_sum] at upper
  refine upper.trans ((sum_le_sum (fun p hp => paid hd sub res hp)).trans ?_)
  apply count_disjoint
  · intro p hp T ht
    obtain ⟨⟨I,hi,left,right⟩,_⟩ := info sub res hp
    exact mem_biUnion.mpr ⟨I,hi,stays (straight I hi) left right ht⟩
  intro p hp q hq T ht hu
  obtain ⟨_,pl,pr,_⟩ := info sub res hp
  obtain ⟨_,ql,qr,_⟩ := info sub res hq
  obtain ⟨al,bl,ar,br⟩ := bounds ht
  obtain ⟨cl,dl,cr,dr⟩ := bounds hu
  have left : (d : ℤ) ∣ p.1-q.1 := by
    rw [show p.1-q.1 = (p.1-a)-(q.1-a) by ring]
    exact dvd_sub pl ql
  have right : (d : ℤ) ∣ p.2-q.2 := by
    rw [show p.2-q.2 = (p.2-a)-(q.2-a) by ring]
    exact dvd_sub pr qr
  exact Prod.ext (equal_residue left (by omega) (by omega))
    (equal_residue right (by omega) (by omega))

end
end Conjectures.Erdos272.Middle.LargeHeightOverlap
