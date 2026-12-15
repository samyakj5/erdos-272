module

public import LeanNext.HighTariff

/-!
The prime-grid overlap in Section lg:coverage-bound of paper/tex/large.tex.
For a pair of endpoints in a fixed residue class, move each end inward
by any of d offsets. All triples obtained by choosing a middle point
are still in the same ordinary interval. The count of these triples
equals d cubed times the original number of middle points on the grid.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightFrame
open Finset
open scoped BigOperators Classical
noncomputable section

variable {T : Block} {x y z : ℤ} {d : ℕ}

def intervals (A : Family) := A.biUnion (powersetCard 3)

def slot (x z : ℤ) : Family := (Ioo x z).image fun y => ({x,y,z} : Block)

theorem endpoints (l : x < y) (r : y < z) :
    lo ({x,y,z} : Block) = x ∧ hi ({x,y,z} : Block) = z := by
  let T : Block := {x,y,z}
  have a : x ∈ T := by simp [T]
  have b : z ∈ T := by simp [T]
  have lmem := lo_mem (show T.Nonempty from ⟨x,a⟩)
  have hmem := hi_mem (show T.Nonempty from ⟨z,b⟩)
  rw [show T = {x,y,z} from rfl,mem_insert,mem_insert,mem_singleton] at lmem hmem
  change lo T = x ∧ hi T = z
  have := lo_le a
  have := le_hi b
  change lo T = x ∨ lo T = y ∨ lo T = z at lmem
  change hi T = x ∨ hi T = y ∨ hi T = z at hmem
  omega

theorem ends (h : T ∈ slot x z) : lo T = x ∧ hi T = z := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact endpoints (mem_Ioo.mp hy).1 (mem_Ioo.mp hy).2

theorem card_slot (x z : ℤ) : (slot x z).card = (z-x-1).toNat := by
  have inj : Set.InjOn (fun y => ({x,y,z} : Block)) (↑(Ioo x z) : Set ℤ) := by
    intro y hy u _ hu
    obtain ⟨a,b⟩ := mem_Ioo.mp hy
    change ({x,y,z} : Block) = {x,u,z} at hu
    have : y ∈ ({x,u,z} : Block) := by rw [← hu]; simp
    rw [mem_insert,mem_insert,mem_singleton] at this
    omega
  rw [slot,card_image_of_injOn inj]
  exact Int.card_Ioo _ _

def offsets (d : ℕ) := range d ×ˢ range d

def cell (x z : ℤ) (p : ℕ × ℕ) := slot (x+p.1) (z-p.2)

def frame (d : ℕ) (x z : ℤ) : Family := (offsets d).biUnion (cell x z)

private theorem mass (d : ℕ) : ∑ p ∈ offsets d, (p.1+p.2+1) = d*d*d := by
  have tri : 2*(∑ i ∈ range d, i)+d = d*d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ]
      nlinarith only [ih]
  rw [offsets,sum_product]
  change (∑ i ∈ range d, ∑ j ∈ range d, (i+j+1)) = d*d*d
  have row (i : ℕ) : ∑ j ∈ range d, (i+j+1) = d*i+(∑ j ∈ range d, j)+d := by
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range,
      smul_eq_mul,smul_eq_mul,mul_one]
  simp_rw [row]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,card_range,
    smul_eq_mul,smul_eq_mul]
  nlinarith only [congrArg (fun v => d*v) tri]

theorem frame_size (room : 2*(d : ℤ) ≤ z-x) :
    (frame d x z).card + d*d*d = d*d*(z-x).toNat := by
  have dis : Set.PairwiseDisjoint (↑(offsets d) : Set (ℕ × ℕ)) (cell x z) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro T ht hu
    obtain ⟨l,r⟩ := ends (show T ∈ slot (x+i.1) (z-i.2) from ht)
    obtain ⟨a,b⟩ := ends (show T ∈ slot (x+j.1) (z-j.2) from hu)
    exact ne (Prod.ext (by omega) (by omega))
  rw [frame,card_biUnion dis,← mass d,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ offsets d, (z-x).toNat := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨l,r⟩ := mem_product.mp hp
      have := mem_range.mp l
      have := mem_range.mp r
      rw [cell,card_slot]
      omega
    _ = _ := by rw [sum_const,smul_eq_mul,offsets,card_product,card_range]

theorem bounds (h : T ∈ frame d x z) :
    x ≤ lo T ∧ lo T < x+d ∧ hi T ≤ z ∧ z < hi T+d := by
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp h
  obtain ⟨l,r⟩ := mem_product.mp hp
  have := mem_range.mp l
  have := mem_range.mp r
  obtain ⟨a,b⟩ := ends (show T ∈ slot (x+p.1) (z-p.2) from h)
  omega

theorem stays {I : Block} (line : Line I 1) (left : x ∈ I) (right : z ∈ I)
    (h : T ∈ frame d x z) : T ∈ powersetCard 3 I := by
  obtain ⟨p,_,h⟩ := mem_biUnion.mp h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (show T ∈ slot (x+p.1) (z-p.2) from h)
  obtain ⟨l,r⟩ := mem_Ioo.mp hy
  have inside (v : ℤ) (a : x ≤ v) (b : v ≤ z) : v ∈ I := by
    apply (line.mem_iff left).mpr
    exact ⟨(lo_le left).trans a,b.trans (le_hi right),by simp⟩
  refine mem_powersetCard.mpr ⟨?_,?_⟩
  · exact insert_subset (inside _ (by omega) (by omega))
      (insert_subset (inside _ (by omega) (by omega))
        (singleton_subset_iff.mpr (inside _ (by omega) (by omega))))
  rw [card_insert_of_notMem (by rw [mem_insert,mem_singleton]; omega),card_pair r.ne]

end
end Conjectures.Erdos272.Middle.LargeHeightFrame
