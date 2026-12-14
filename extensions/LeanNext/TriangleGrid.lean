module

public import LeanNext.PairShape
public import LeanNext.TriangleCost

/-!
Proposition pairs-pre, paper/tex/pairs.tex lines 575–585.
For a fixed step, count endpoint pairs of progressions through two
vertices of the triangle. The outer-pair grid is exactly the intersection
of the two adjacent-pair grids when all three differences are compatible.
The subtraction therefore takes place before restricting to the family.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TriangleGrid
open Finset
open scoped BigOperators Classical
noncomputable section

variable {F G : Family} {S : Block} {n d : ℕ} {a b i j x y z : ℤ} {p : Pair}

/-- The one-pair count when the difference is divisible by d. -/
def J (n d : ℕ) (i j : ℤ) : ℕ :=
  (1 + (i-1).toNat / d) * (1 + ((n : ℤ)-j).toNat / d) -
    (if j-i = (d : ℤ) then 1 else 0)

/-- Zero, one or three compatible differences. -/
def bound (n d : ℕ) (x y z : ℤ) : ℕ :=
  if (d : ℤ) ∣ y-x then
    if (d : ℤ) ∣ z-y then J n d x y + J n d y z - J n d x z
    else J n d x y
  else if (d : ℤ) ∣ z-y then J n d y z
  else if (d : ℤ) ∣ z-x then J n d x z
  else 0

def ray (d : ℕ) (a b : ℤ) : Block :=
  seqAP a d (1 + (b-a).toNat / d)

private theorem mem_ray (hd : 0 < d) (hab : a ≤ b) :
    x ∈ ray d a b ↔ a ≤ x ∧ x ≤ b ∧ (d : ℤ) ∣ x-a := by
  have limit (k : ℕ) : k < 1 + (b-a).toNat / d ↔ (k : ℤ) * d ≤ b-a := by
    rw [add_comm 1, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd,
      ← Int.ofNat_le, Nat.cast_mul, Int.toNat_of_nonneg (sub_nonneg.mpr hab)]
  rw [ray,mem_seqAP]
  constructor
  · rintro ⟨k,hk,rfl⟩
    have h₁ := (limit k).mp hk
    have h₂ := mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg d)
    exact ⟨by omega,by omega,by rw [add_sub_cancel_left]; exact dvd_mul_left _ _⟩
  rintro ⟨hx,hx',t,ht⟩
  have ht' : 0 ≤ t := nonneg_of_mul_nonneg_right
    (by omega : 0 ≤ (d : ℤ)*t) (by omega : 0 < (d : ℤ))
  refine ⟨t.toNat,(limit _).mpr ?_,?_⟩
  · rw [Int.toNat_of_nonneg ht',mul_comm t]
    omega
  rw [Int.toNat_of_nonneg ht',mul_comm t]
  omega

def left (d : ℕ) (i : ℤ) : Block :=
  (ray d (-i) (-1)).image fun t => -t

private theorem mem_left (hd : 0 < d) (hi : 1 ≤ i) :
    x ∈ left d i ↔ 1 ≤ x ∧ x ≤ i ∧ (d : ℤ) ∣ i-x := by
  rw [left,mem_image]
  have h : -i ≤ (-1 : ℤ) := by omega
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨hl,hr,hv⟩ := (mem_ray hd h).mp ht
    exact ⟨by omega,by omega,by rwa [show i - -t = t - -i by omega]⟩
  rintro ⟨hl,hr,hv⟩
  refine ⟨-x,(mem_ray hd h).mpr ⟨by omega,by omega,?_⟩,neg_neg x⟩
  rwa [show -x - -i = i-x by omega]

private theorem left_card (hd : 0 < d) (i : ℤ) :
    (left d i).card = 1 + (i-1).toNat / d := by
  have inj : Function.Injective (fun t : ℤ => -t) := by
    intro s t h
    change -s = -t at h
    omega
  rw [left,card_image_of_injective _ inj,ray,seqAP_card _ hd,
    show (-1 : ℤ) - -i = i-1 by omega]

/-- Endpoint pairs before testing compatibility of the two vertices.
The width test excludes progressions having just two terms. -/
def grid (n d : ℕ) (i j : ℤ) : Pool :=
  (left d i ×ˢ ray d j n).filter fun p => (d : ℤ) < p.2-p.1

private theorem mem_grid :
    p ∈ grid n d i j ↔ (p.1 ∈ left d i ∧ p.2 ∈ ray d j n) ∧ (d : ℤ) < p.2-p.1 := by
  rw [grid,mem_filter,mem_product]

theorem grid_card (hd : 0 < d) (hi : 1 ≤ i) (hj : j ≤ (n : ℤ))
    (hij : i < j) (hv : (d : ℤ) ∣ j-i) : (grid n d i j).card = J n d i j := by
  let R := left d i ×ˢ ray d j n
  have size : R.card = (1 + (i-1).toNat / d) * (1 + ((n : ℤ)-j).toNat / d) := by
    unfold R
    rw [card_product,left_card hd,ray,seqAP_card _ hd]
  have limits (p : Pair) (hp : p ∈ R) : p.1 ≤ i ∧ j ≤ p.2 := by
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    exact ⟨((mem_left hd hi).mp hl).2.1,((mem_ray hd hj).mp hr).1⟩
  have width := Int.le_of_dvd (by omega : 0 < j-i) hv
  by_cases h : j-i = (d : ℤ)
  · have corner : (i,j) ∈ R :=
      mem_product.mpr ⟨(mem_left hd hi).mpr ⟨hi,le_rfl,by simp⟩,
        (mem_ray hd hj).mpr ⟨le_rfl,hj,by simp⟩⟩
    have eq : grid n d i j = R.erase (i,j) := by
      ext p
      rw [grid,mem_filter,mem_erase]
      change (p ∈ R ∧ (d : ℤ) < p.2-p.1) ↔ _
      constructor
      · rintro ⟨hp,hp'⟩
        refine ⟨?_,hp⟩
        rintro rfl
        change (d : ℤ) < j-i at hp'
        omega
      rintro ⟨hne,hp⟩
      obtain ⟨h₁,h₂⟩ := limits p hp
      refine ⟨hp,?_⟩
      by_contra! hle
      exact hne (Prod.ext (by change p.1 = i; omega) (by change p.2 = j; omega))
    rw [eq,card_erase_of_mem corner,size,J,ite_eq_left h]
  have eq : grid n d i j = R := by
    apply Subset.antisymm (filter_subset ..)
    intro p hp
    obtain ⟨h₁,h₂⟩ := limits p hp
    exact mem_filter.mpr ⟨hp,by omega⟩
  rw [eq,size,J,ite_eq_right h,Nat.sub_zero]

/-- The endpoints supporting both adjacent pairs are exactly those
supporting the two extreme vertices. -/
theorem grid_inter (hd : 0 < d) (hx : 1 ≤ x) (hz : z ≤ (n : ℤ))
    (xy : x < y) (yz : y < z) (hxy : (d : ℤ) ∣ y-x) (hyz : (d : ℤ) ∣ z-y) :
    grid n d x y ∩ grid n d y z = grid n d x z := by
  ext p
  rw [mem_inter,mem_grid,mem_grid,mem_grid]
  constructor
  · rintro ⟨⟨⟨hl,_⟩,hw⟩,⟨⟨_,hr⟩,_⟩⟩
    exact ⟨⟨hl,hr⟩,hw⟩
  rintro ⟨⟨hl,hr⟩,hw⟩
  obtain ⟨h₁,h₂,h₃⟩ := (mem_left hd hx).mp hl
  obtain ⟨h₄,h₅,h₆⟩ := (mem_ray hd hz).mp hr
  refine ⟨⟨⟨hl,?_⟩,hw⟩,⟨⟨?_,hr⟩,hw⟩⟩
  · apply (mem_ray hd (show y ≤ (n : ℤ) by omega)).mpr
    refine ⟨by omega,h₅,?_⟩
    rw [show p.2-y = (p.2-z)+(z-y) by omega]
    exact dvd_add h₆ hyz
  apply (mem_left hd (show 1 ≤ y by omega)).mpr
  refine ⟨h₁,by omega,?_⟩
  rw [show y-p.1 = (y-x)+(x-p.1) by omega]
  exact dvd_add hxy h₃

def slots (n d : ℕ) (i j : ℤ) : Pool :=
  if (d : ℤ) ∣ j-i then grid n d i j else ∅

/-- All endpoint pairs for the three possible vertex pairs. -/
def choices (n d : ℕ) (x y z : ℤ) : Pool :=
  (slots n d x y ∪ slots n d y z) ∪ slots n d x z

theorem choices_card (hd : 0 < d) (hx : 1 ≤ x) (hz : z ≤ (n : ℤ))
    (xy : x < y) (yz : y < z) : (choices n d x y z).card = bound n d x y z := by
  have xz := xy.trans yz
  have y₁ : 1 ≤ y := by omega
  have y₂ : y ≤ (n : ℤ) := by omega
  by_cases hxy : (d : ℤ) ∣ y-x
  · by_cases hyz : (d : ℤ) ∣ z-y
    · have hxz : (d : ℤ) ∣ z-x := by
        rw [show z-x = (z-y)+(y-x) by omega]
        exact dvd_add hyz hxy
      have inter := grid_inter hd hx hz xy yz hxy hyz
      have sub : grid n d x z ⊆ grid n d x y ∪ grid n d y z := by
        rw [← inter]
        exact fun _ h => mem_union_left _ (mem_inter.mp h).1
      have counts := card_union_add_card_inter (grid n d x y) (grid n d y z)
      rw [inter,grid_card hd hx hz xz hxz,grid_card hd hx y₂ xy hxy,
        grid_card hd y₁ hz yz hyz] at counts
      simp only [choices,slots,bound,ite_eq_left hxy,ite_eq_left hyz,ite_eq_left hxz,union_eq_left.mpr sub]
      omega
    have hxz : ¬ (d : ℤ) ∣ z-x := by
      intro h
      apply hyz
      rw [show z-y = (z-x)-(y-x) by omega]
      exact dvd_sub h hxy
    simp only [choices,slots,bound,ite_eq_left hxy,ite_eq_right hyz,ite_eq_right hxz,union_empty]
    exact grid_card hd hx y₂ xy hxy
  by_cases hyz : (d : ℤ) ∣ z-y
  · have hxz : ¬ (d : ℤ) ∣ z-x := by
      intro h
      apply hxy
      rw [show y-x = (z-x)-(z-y) by omega]
      exact dvd_sub h hyz
    simp only [choices,slots,bound,ite_eq_right hxy,ite_eq_left hyz,ite_eq_right hxz,empty_union,union_empty]
    exact grid_card hd y₁ hz yz hyz
  by_cases hxz : (d : ℤ) ∣ z-x
  · simp only [choices,slots,bound,ite_eq_right hxy,ite_eq_right hyz,ite_eq_left hxz,empty_union]
    exact grid_card hd hx hz xz hxz
  simp only [choices,slots,bound,ite_eq_right hxy,ite_eq_right hyz,ite_eq_right hxz,empty_union,card_empty]

private theorem in_slots (hs : S ⊆ board n) (line : Line S d)
    (hc : 3 ≤ S.card) (si : i ∈ S) (sj : j ∈ S) :
    (lo S,hi S) ∈ slots n d i j := by
  have h₁ := (mem_board.mp (hs si)).1
  have h₂ := (mem_board.mp (hs sj)).2
  have limits := line.bounds hs
  rw [slots,ite_eq_left (line.divides si sj),mem_grid]
  refine ⟨⟨(mem_left line.pos h₁).mpr ⟨limits.1,lo_le si,line.divides (lo_mem line.ne) si⟩,
    (mem_ray line.pos h₂).mpr ⟨le_hi sj,limits.2.1,line.divides sj (hi_mem line.ne)⟩⟩,?_⟩
  change (d : ℤ) < hi S - lo S
  rw [line.width]
  have hd := line.pos
  simpa only [one_mul] using mul_lt_mul_of_pos_right
    (show (1 : ℤ) < (S.card : ℤ)-1 by omega) (show 0 < (d : ℤ) by omega)

/-- The estimate also applies after adjoining missing intervals, because
it requires only the two-vertex covering property and the fixed step. -/
theorem count (hb : Inside n G) (hd : 0 < d) (hx : 1 ≤ x) (hz : z ≤ (n : ℤ))
    (xy : x < y) (yz : y < z) (lines : ∀ S ∈ G, Line S d ∧ 3 ≤ S.card)
    (cover : ∀ S ∈ G, (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S)) :
    G.card ≤ bound n d x y z := by
  rw [← choices_card hd hx hz xy yz]
  apply count_inj (fun S => (lo S,hi S))
  · intro S hS
    obtain ⟨hl,hs⟩ := lines S hS
    rw [choices]
    rcases cover S hS with h | h | h
    · exact mem_union_left _ (mem_union_left _ (in_slots (hb hS) hl hs h.1 h.2))
    · exact mem_union_right _ (in_slots (hb hS) hl hs h.1 h.2)
    exact mem_union_left _ (mem_union_right _ (in_slots (hb hS) hl hs h.1 h.2))
  intro S hS T hT e
  exact (lines S hS).1.ext (lines T hT).1 (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem step_bound_of_cover (hb : Inside n F) (hd : 0 < d)
    (hx : 1 ≤ x) (hz : z ≤ (n : ℤ)) (xy : x < y) (yz : y < z)
    (cover : ∀ S ∈ F, (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S)) :
    (byStep (regular F) d).card ≤ bound n d x y z := by
  have sub := (byStep_sub (regular F) d).trans (regular_sub F)
  refine count (hb.sub sub) hd hx hz xy yz ?_ (fun S hs => cover S (sub hs))
  intro S hs
  obtain ⟨hr,rfl⟩ := mem_byStep.mp hs
  obtain ⟨_,h₁,h₂⟩ := mem_regular.mp hr
  exact ⟨h₁.line,h₂⟩

/-- The per-step triangle bound for the actual family. -/
theorem step_bound (hb : Inside n F) (ht : PairShape.Triangle F n x y z) (hd : 0 < d) :
    (byStep (regular F) d).card ≤ bound n d x y z :=
  step_bound_of_cover hb hd (mem_board.mp ht.x_mem).1 (mem_board.mp ht.z_mem).2
    ht.lt_xy ht.lt_yz ht.cover

/-- The smaller of the ordinary progression allowance and the
triangle count is taken separately for each step. -/
def cost (n d : ℕ) (x y z : ℤ) : ℕ :=
  min (TriangleCost.cap ((n-1)/d)) (bound n d x y z)

variable {m : ℕ}

theorem step_cost (hf : Good F) (hb : Inside (m+1) F)
    (ht : PairShape.Triangle F (m+1) x y z) (hd : 0 < d) :
    (byStep (regular F) d).card ≤ cost (m+1) d x y z := by
  rw [cost,Nat.add_sub_cancel]
  exact le_min (TriangleCost.step_bound hf hb hd) (step_bound hb ht hd)

theorem regular_bound (hf : Good F) (hb : Inside (m+1) F)
    (ht : PairShape.Triangle F (m+1) x y z) :
    (regular F).card ≤ ∑ d ∈ Icc 1 (m/2), cost (m+1) d x y z := by
  rw [RegularEstimate.truncate hf hb]
  exact sum_le_sum fun _ hd => step_cost hf hb ht (mem_Icc.mp hd).1

/-- The bound preceding the final possible excess in the triangle case. -/
theorem triangle_bound (hf : Good F) (hb : Inside (m+1) F)
    (ht : PairShape.Triangle F (m+1) x y z) :
    F.card ≤ (∑ d ∈ Icc 1 (m/2), cost (m+1) d x y z) + 3*m := by
  have nonreg := TriangleCost.nonregular_of_cover hf hb ht.lt_xy.ne
    (ht.lt_xy.trans ht.lt_yz).ne ht.lt_yz.ne ht.cover
  rw [Nat.add_sub_cancel] at nonreg
  exact nonreg.trans (Nat.add_le_add_right (regular_bound hf hb ht) _)

end
end Conjectures.Erdos272.Middle.TriangleGrid
