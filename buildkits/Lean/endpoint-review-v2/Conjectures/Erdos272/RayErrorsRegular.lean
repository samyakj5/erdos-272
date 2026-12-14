module

public import Conjectures.Erdos272.Holes
public import Conjectures.Erdos272.Regular

/-! A sharp aggregate allowance for the regular rows, retaining the deficit
from the ordinary intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace RegularEstimate

variable {F : Family} {n d l r m : ℕ} {U : Pool}

/-- A pivot strictly inside the grid excludes the singleton and both
incident pairs. At an endpoint the rectangle is narrow enough. -/
theorem grid_cap (h : Grid U l r) : 2 ≤ l+r ∧ 4*U.card + 8 ≤ (l+r)^2+4*(l+r) := by
  obtain ⟨p,hp,_⟩ := h.left
  have hw := h.long p hp
  obtain ⟨⟨h1,_⟩,⟨_,h2⟩⟩ := mem_box.mp (h.cells hp)
  have h3 : 2 ≤ l+r := by omega
  refine ⟨h3,?_⟩
  by_cases he : 0 < l ∧ 0 < r
  · let E : Pool := {(-1,0),(0,0),(0,1)}
    have ec : E.card = 3 := by decide
    have ed : Disjoint E U := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      have hh := h.long x hy
      simp only [E,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> norm_num at hh
    have es : E ⊆ box l r := by
      intro x hx
      simp only [E,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> rw [mem_box] <;> dsimp only <;> omega
    have hc := card_le_card (union_subset es h.cells)
    rw [card_union_of_disjoint ed,ec,card_box] at hc
    have hc' := product_bound l r
    rw [sq]
    omega
  · let E : Pool := if l=0 then {(0,0),(0,1)} else {(-1,0),(0,0)}
    have ec : E.card = 2 := by unfold E; split <;> decide
    have ed : Disjoint E U := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      have hh := h.long x hy
      unfold E at hx
      split at hx <;> simp only [mem_insert,mem_singleton] at hx <;>
        rcases hx with rfl|rfl <;> norm_num at hh
    have es : E ⊆ box l r := by
      intro x hx
      unfold E at hx
      split at hx <;> simp only [mem_insert,mem_singleton] at hx <;>
        rcases hx with rfl|rfl <;> rw [mem_box] <;> dsimp only <;> omega
    have hc := card_le_card (union_subset es h.cells)
    have h4 : 4 ≤ (l+r)^2 := Nat.pow_le_pow_left h3 2
    have h5 : l*r = 0 := by
      rcases (show l=0 ∨ r=0 by omega) with h|h <;> simp [h]
    rw [card_union_of_disjoint ed,ec,card_box,h5] at hc
    omega

theorem step_cap (hf : Good F) (hb : Inside (m+1) F) (hd : 0 < d)
    (he : (byStep (regular F) d).Nonempty) :
    2 ≤ m/d ∧ 4*(byStep (regular F) d).card + 8 ≤ (m/d)^2+4*(m/d) := by
  obtain ⟨c, hs⟩ := byStep_anchor hf Subset.rfl he
  obtain ⟨l,r,hg⟩ := hs.grid he
  have h0 := (hs.bounds (hb.sub (step_sub Subset.rfl d)) hg).2.2
  have h1 := (Nat.le_div_iff_mul_le hd).mpr (show (l+r)*d ≤ m by omega)
  obtain ⟨h2,h3⟩ := grid_cap hg
  rw [hs.count] at h3
  exact ⟨h2.trans h1,h3.trans (Nat.add_le_add (Nat.pow_le_pow_left h1 2)
    (Nat.mul_le_mul_left _ h1))⟩

theorem loose_cap (hf : Good F) (hb : Inside (m+1) F) (hd : 0 < d) :
    8*(byStep (regular F) d).card ≤ 3*(m/d)^2 := by
  by_cases he : (byStep (regular F) d).Nonempty
  · have h := (step_cap hf hb hd he).2
    generalize m/d = j at h ⊢
    zify at h ⊢
    nlinarith only [h,sq_nonneg ((j:ℤ)-4)]
  simp [not_nonempty_iff_eq_empty.mp he]

def scale : ℕ := 100000000

def ceilingSum (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => ceilingSum p k + (scale/(k+1)^p+1)

set_option maxRecDepth 8192 in
theorem checked : ceilingSum 1 1000 ≤ 750000000 ∧ ceilingSum 2 1000 ≤ 164400000 := by
  decide +kernel

theorem ceiling_eq (p k : ℕ) : ceilingSum p k =
    ∑ d ∈ Icc 1 k, (scale/d^p+1) := by
  induction k with
  | zero => simp [ceilingSum]
  | succ k ih => rw [ceilingSum,ih,sum_Icc_succ_top (by omega)]

theorem floor_bound (m p : ℕ) :
    scale * (∑ d ∈ Icc 1 1000, (m/d)^p) ≤ ceilingSum p 1000 * m^p := by
  rw [ceiling_eq,mul_sum,sum_mul]
  apply sum_le_sum
  intro d hd
  have hp : 0 < d^p := pow_pos (mem_Icc.mp hd).1 _
  have h1 : scale ≤ (scale/d^p+1)*d^p := by
    rw [add_mul,one_mul]
    exact Nat.le_of_lt (Nat.lt_div_mul_add hp)
  apply (Nat.mul_le_mul_right _ h1).trans
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le _ _) _)

theorem head_count (hf : Good F) (hb : Inside (m+1) F) (hm : 4999 ≤ m) :
    2000 * (4*(∑ d ∈ Icc 1 1000, (byStep (regular F) d).card) +
        Holes.deficit (m+1) (byStep (regular F) 1)) + 15976000 ≤
      3288*m^2+60000*m := by
  let A := byStep (regular F) 1
  have ha : ∀ I ∈ A, Line I 1 := fun _ hi => byStep_line Subset.rfl hi
  obtain ⟨c,hc⟩ := Holes.atlas_of hf hb (step_sub Subset.rfl 1) ha
  have cap (d : ℕ) (hd : d ∈ Icc 1 1000) :
      4*(byStep (regular F) d).card+8+(if d=1 then Holes.deficit (m+1) A else 0) ≤
      (m/d)^2 + 4*(m/d) + (if d=1 then 12 else 0) := by
    by_cases h : d=1
    · subst d
      simp only [ite_true,Nat.div_one]
      have ht := hc.eq
      change 4*A.card+8+Holes.deficit (m+1) A ≤ _
      nlinarith only [ht]
    simp only [ite_eq_right h, add_zero]
    by_cases he : (byStep (regular F) d).Nonempty
    · exact (step_cap hf hb (mem_Icc.mp hd).1 he).2
    have h2 : 2 ≤ m/d := (Nat.le_div_iff_mul_le (mem_Icc.mp hd).1).mpr (by
      have := (mem_Icc.mp hd).2
      omega)
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    omega
  have hh := sum_le_sum cap
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,Nat.card_Icc,
    sum_ite_eq',mem_Icc,le_refl,true_and,ite_eq_left (by decide : 1 ≤ (1000 : ℕ))] at hh
  have h1 := (floor_bound m 1).trans (Nat.mul_le_mul_right _ checked.1)
  have h2 := (floor_bound m 2).trans (Nat.mul_le_mul_right _ checked.2)
  simp only [pow_one] at h1
  unfold scale at h1 h2
  unfold A at hh
  omega

theorem telescope (m : ℕ) (hd : 0 < d) :
    (m/(d+1))^2 + m^2/(d+1) ≤ m^2/d := by
  have h : (d+1)*(m/(d+1))^2 ≤ m^2/(d+1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < d+1)]
    have ht := Nat.pow_le_pow_left (Nat.div_mul_le_self m (d+1)) 2
    apply le_trans _ ht
    exact le_of_eq (by ring)
  rw [Nat.le_div_iff_mul_le hd]
  have hx := Nat.div_mul_le_self (m^2) (d+1)
  nlinarith only [h,hx]

theorem tail_count (hf : Good F) (hb : Inside (m+1) F)
    {k : ℕ} (hk : 1000 ≤ k) :
    8 * (∑ d ∈ Ioc 1000 k, (byStep (regular F) d).card) + 3*(m^2/k) ≤
      3*(m^2/1000) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_succ_top hk]
    have ha := telescope m (by omega : 0 < k)
    have hb' := loose_cap hf hb (by omega : 0 < k+1)
    omega

theorem truncate (hf : Good F) (hb : Inside (m+1) F) :
    (regular F).card = ∑ d ∈ Icc 1 (m/2), (byStep (regular F) d).card := by
  rw [steps_count hb]
  symm
  apply sum_subset (Icc_subset_Icc le_rfl (by omega))
  intro d hd hn
  have h1 := (mem_Icc.mp hd).1
  by_contra he
  have hh := (step_cap hf hb h1 (card_pos.mp (Nat.pos_of_ne_zero he))).1
  have ht := (Nat.le_div_iff_mul_le h1).mp hh
  exact hn (mem_Icc.mpr ⟨h1,by omega⟩)

theorem regular_aux (hf : Good F) (hb : Inside (m+1) F) (hm : 4999 ≤ m) :
    4000 * (regular F).card + 1000 * Holes.deficit (m+1) (byStep (regular F) 1) ≤
      1650*(m+1)^2 := by
  have hu : Icc 1 (m/2) = Icc 1 1000 ∪ Ioc 1000 (m/2) := by ext; simp; omega
  have hd : Disjoint (Icc 1 1000) (Ioc 1000 (m/2)) := by
    rw [disjoint_left]
    intro j hj hk
    exact (not_lt_of_ge (mem_Icc.mp hj).2) (mem_Ioc.mp hk).1
  rw [truncate hf hb,hu,sum_union hd]
  have hs := head_count hf hb hm
  have ht := tail_count hf hb (by omega : 1000 ≤ m/2)
  have ht' := Nat.div_mul_le_self (m^2) 1000
  have hm' : 2*m ≤ m^2/(m/2) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < m/2)]
    have hw : 2*(m/2) ≤ m := Nat.mul_div_le m 2
    nlinarith only [Nat.mul_le_mul_left m hw]
  have bound : 3291*m^2+54000*m ≤ 3300*(m+1)^2+15976000 := by
    have hx := Nat.mul_le_mul hm hm
    nlinarith only [hm,hx,Nat.mul_le_mul_left m hm]
  omega

end RegularEstimate

/-- At n≥5000 the regular members and one quarter of the missing interval
cells together use at most 0.4125 n² rows. -/
theorem regular5000 {F : Family} {n : ℕ} (hf : Good F) (hb : Inside n F) (hn : 5000 ≤ n) :
    4000 * (regular F).card + 1000 * Holes.deficit n (byStep (regular F) 1) ≤ 1650*n^2 := by
  cases n with
  | zero => omega
  | succ m => exact RegularEstimate.regular_aux hf hb (by omega)

end
end Conjectures.Erdos272
