module

public import Conjectures.Erdos272.PineShift

/-! Turn the interval expansion into a common set of distinguished labels. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Pine
set_option maxRecDepth 16000
open Holes CloseRows
variable {n k d r s Δ u : ℕ} {a x y z : ℤ} {A F G : Family} {S I J Z : Block}

def Room (Δ u : ℕ) : Prop :=
  1400 ≤ u ∧ u ≤ unit ∧ 4*Δ*unit+(2*u+1400-unit)^2 < (u-1400)^2

theorem push (h : Atlas n A a) (hn : 740 ≤ n) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hc : Room Δ u) :
    ∃ r, 2*r ≤ n ∧ n*unit ≤ u*n + 2*r*unit ∧ Gap A r := by
  obtain ⟨h₀,h₁,h₂⟩ := hc
  let q := u*n/unit
  let r := (n-q+1)/2
  have hh : q*unit ≤ u*n := Nat.div_mul_le_self .. 
  have hh' : u*n < (q+1)*unit := by
    exact (Nat.div_lt_iff_lt_mul unit_pos).mp (Nat.lt_succ_self q)
  have hq : 1 ≤ q ∧ q ≤ n := by
    have hv : u*n ≤ unit*n := Nat.mul_le_mul_right n h₁
    have hw : 1400*n ≤ u*n := Nat.mul_le_mul_right n h₀
    unfold unit at *
    omega
  have hr : 2*r ≤ n := by unfold r; omega
  have hr₀ : n ≤ 2*r+q := by unfold r; omega
  have hr₁ : q ≤ n+1-2*r := by unfold r; omega
  have hq' : n*unit ≤ u*n+2*r*unit := by
    have hv := Nat.mul_le_mul_right unit hr₀
    rw [add_mul,mul_comm n] at hv
    nlinarith only [hv,hh]
  refine ⟨r,hr,hq',gap h hr ?_⟩
  have hv : (u-1400)*n ≤ (n+1-2*r)*unit := by
    rw [Nat.sub_mul]
    unfold unit at *
    omega
  have hw : (n+1-4*r)*unit ≤ (2*u+1400-unit)*n := by
    by_cases hh : 4*r ≤ n+1
    · rw [Nat.sub_mul (2*u+1400) unit n]
      apply Nat.le_sub_of_add_le
      have hc : unit ≤ 1400*n := by unfold unit; omega
      nlinarith only [hc,hq',congrArg (fun v => v*unit) (Nat.sub_add_cancel hh)]
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hh),zero_mul]
    exact Nat.zero_le _
  apply Nat.lt_of_mul_lt_mul_right (a:=unit^2)
  nlinarith only [Nat.mul_le_mul_right unit hu,Nat.pow_le_pow_left hv 2,Nat.pow_le_pow_left hw 2,
    Nat.mul_lt_mul_of_pos_right h₂ (show 0 < n^2 by positivity)]

theorem carries (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hS : S ∈ F) (hj : J ∈ A) (hx : x ∈ core S) (hl : lo J + ((s:ℤ)+1)*d ≤ x)
    (hr : x+((s:ℤ)+1)*d ≤ hi J) (hz : z ∈ fringe S) : z ∉ J := by
  intro hz'
  have hp : (core S \ away n A z).card ≤ f S+1 :=
    outside_card l.good l.inside subset_union_right (fun _ hi => l.atlas.line hi)
      (mem_union_left _ (hf hS)) (l.crooked (hf hS)) (core_longest (h.ne hS)) (h.line hS) hz
  obtain ⟨y,hy,hxy,hyx⟩ : ∃ y ∈ short d S, x ≤ y ∧ y ≤ x+((s:ℤ)+1)*d := by
    rcases h.split hS hx with hm|hm
    · exact ⟨x,hm,le_rfl,le_add_of_nonneg_right (by positivity)⟩
    exact ⟨_,hm,le_add_of_nonneg_right (by positivity),le_rfl⟩
  have hi : (range (f S+2)).card ≤ (core S \ away n A z).card := by
    apply count_inj (fun i : ℕ => y-(i:ℤ)*d)
    · intro i hi
      have hw := mem_range.mp hi
      have hv := h.count hS
      have ht : (i:ℤ)*d ≤ ((s:ℤ)+1)*d := mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg d)
      refine mem_sdiff.mpr ⟨trim_start (h.line hS) (shrink hy (by omega)),?_⟩
      intro hw
      apply (mem_away.mp hw).2 J hj hz'
      rw [(l.atlas.line hj).interval]
      have hu : 0 ≤ (i:ℤ)*d := by positivity
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    intro i _ j _ he
    have hd : (d:ℤ) ≠ 0 := by have := h.step_pos; omega
    exact Nat.cast_injective (R:=ℤ) (mul_right_cancel₀ hd (by omega))
  rw [card_range] at hi
  omega

theorem palette (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hh : Gap A r) (hr : (s+1)*d ≤ r) :
    ∃ V ⊆ Z, V.card + 2*r ≤ n ∧ ∀ S ∈ F, ∃ z ∈ V, z ∈ fringe S := by
  obtain ⟨I,hI,J,hJ,hlo,hhi⟩ := hh
  have h₁ := l.atlas.line hI
  have h₂ := l.atlas.line hJ
  have hw₁ := h₁.width
  have hw₂ := h₂.width
  let V := Z ∩ (I ∪ (board n \ J))
  refine ⟨V,inter_subset_left,?_,?_⟩
  · have h₀ := (card_le_card (show V ⊆ I ∪ (board n \ J) from inter_subset_right)).trans
      (card_union_le ..)
    have hh := card_sdiff_add_card_eq_card (l.atlas.inside hJ)
    rw [card_board] at hh
    omega
  intro S hs
  obtain ⟨x,hx,hx'⟩ := l.good.hits (mem_union_left A (hf hs)) (mem_union_right G hI) (h.ne hs)
  by_cases hxc : x ∈ core S
  case neg =>
    have hz : x ∈ fringe S := mem_sdiff.mpr ⟨hx,hxc⟩
    exact ⟨x,mem_inter.mpr ⟨h.labels hs hz,mem_union_left _ hx'⟩,hz⟩
  obtain ⟨z,hz⟩ := card_pos.mp (h.positive hs)
  have hh : ((s:ℤ)+1)*d ≤ r := by exact_mod_cast hr
  have hu := carries l h hf hs hJ hxc (by have := lo_le hx'; omega)
    (by have := le_hi hx'; omega) hz
  have hzb := h.inside hs (mem_sdiff.mp hz).1
  exact ⟨z,mem_inter.mpr ⟨h.labels hs hz,mem_union_right _ (mem_sdiff.mpr ⟨hzb,hu⟩)⟩,hz⟩

end ShortBound.Pine
end
end Conjectures.Erdos272
