module

public import Conjectures.Erdos272.ProbeFan

/-! Charge only the actual rows meeting a given stripe through a fringe point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace CloseRows

variable {Z : Block} {v g : ℕ}

theorem Batch.fan_force (h : Batch n k s d Z G)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x y, (touch (column G d x) (Z ∩ stripe n d y)).card ≤ b)
    (hs : S ∈ G) (ho : S ∉ column G d x) (hc : b+s*v < (column G d x).card) :
    ∃ z ∈ Z ∩ stripe n d x, z ∈ fringe S := by
  by_contra hq
  let E := (Z ∩ core S) ∪ fringe S
  have he : (touch (column G d x) E).card ≤ b+s*v := by
    let H := column G d x
    have ht : touch H E ⊆ touch H (Z ∩ stripe n d (lo (core S))) ∪ touch H (fringe S) := by
      intro T ht
      obtain ⟨ht,y,hy,hi⟩ := mem_filter.mp ht
      rcases mem_union.mp hy with hy|hy
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,y,on_grid h hs hy,hi⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,y,hy,hi⟩)
    exact (card_le_card ht).trans ((card_union_le ..).trans (Nat.add_le_add (hw _ _)
      ((touch_card (hv x) _).trans (Nat.mul_le_mul_right _ (h.count hs)))))
  have hh : column G d x ⊆ touch (column G d x) E := by
    intro T ht
    have ht' := column_sub _ _ _ ht
    obtain ⟨y,hy,hy'⟩ := h.good.hits hs ht' (h.ne hs)
    refine mem_filter.mpr ⟨ht,y,?_⟩
    have hv' : y ∈ fringe T := by
      apply mem_sdiff.mpr
      refine ⟨hy',fun hc' => ?_⟩
      by_cases hi : y ∈ core S
      · exact ho (h.core_inter hs ht hi hc')
      have ha : y ∈ fringe S := mem_sdiff.mpr ⟨hy,hi⟩
      exact hq ⟨y,mem_inter.mpr ⟨h.labels hs ha,h.in_stripe ht hc'⟩,ha⟩
    refine ⟨?_,hv'⟩
    by_cases hi : y ∈ core S
    · exact mem_union_left _ (mem_inter.mpr ⟨h.labels ht' hv',hi⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hy,hi⟩)
  exact hc.not_ge ((card_le_card hh).trans he)

theorem Batch.fan_other (h : Batch n k s d Z G)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x y, (touch (column G d x) (Z ∩ stripe n d y)).card ≤ b)
    (hc : b+s*v < (column G d x).card) (y : ℤ) :
    (column (G \ column G d x) d y).card ≤ b := by
  have hs : column (G \ column G d x) d y ⊆ touch (column G d y) (Z ∩ stripe n d x) := by
    intro T ht
    obtain ⟨ht,hd⟩ := mem_column.mp ht
    obtain ⟨ht,he⟩ := mem_sdiff.mp ht
    exact mem_filter.mpr ⟨mem_column.mpr ⟨ht,hd⟩,h.fan_force hv hw ht he hc⟩
  exact (card_le_card hs).trans (hw y x)

theorem Batch.fan_remainder (h : Batch n k s d Z G)
    (hg : ∀ z, (fans G z).card ≤ g)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x y, (touch (column G d x) (Z ∩ stripe n d y)).card ≤ b)
    (hc : b+s*v < (column G d x).card) :
    (G \ column G d x).card ≤ (2*s-1)*b+s*g := by
  let H := G \ column G d x
  have hs : H ⊆ G := sdiff_subset
  have hg' (z : ℤ) : (fans H z).card ≤ g :=
    (card_le_card (filter_subset_filter _ hs)).trans (hg z)
  have hj (S : Block) (hS : S ∈ H) :
      (fringe S \ stripe n d x).card ≤ s-1 := by
    obtain ⟨z,hz,hz'⟩ := h.fan_force hv hw (hs hS) (mem_sdiff.mp hS).2 hc
    have ht : fringe S \ stripe n d x ⊆ (fringe S).erase z := by
      intro y hy
      obtain ⟨hy,hno⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨fun he => hno (he.symm ▸ (mem_inter.mp hz).2),hy⟩
    have hh := card_le_card ht
    rw [card_erase_of_mem hz'] at hh
    exact hh.trans (Nat.sub_le_sub_right (h.count (hs hS)) _)
  have hno (S : Block) (hS : S ∈ H) (y : ℤ) (hy : y ∈ core S) : y ∉ stripe n d x := by
    intro hy'
    exact (mem_sdiff.mp hS).2 (mem_column.mpr ⟨hs hS,across (mem_stripe.mp hy').2
      (mem_column.mp (h.entry (hs hS) hy)).2⟩)
  obtain ⟨S,hS⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
  have hp := h.positive (column_sub _ _ _ hS)
  have hq := h.count (column_sub _ _ _ hS)
  rw [show 2*s-1 = 2*(s-1)+1 by omega]
  exact (h.sub hs).other_columns hg' (h.fan_other hv hw hc) hj hno


theorem Batch.fan_total {M : ℕ} (h : Batch n k s d Z G)
    (hg : ∀ z, (fans G z).card ≤ g)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x y, (touch (column G d x) (Z ∩ stripe n d y)).card ≤ b)
    (he : ∀ x, (column G d x).card*ShortBound.unit ≤ M*n)
    (hm : ∀ x, (Z ∩ stripe n d x).card ≤ m) :
    G.card*ShortBound.unit ≤ max ((2*s+1)*(b+s*v)*ShortBound.unit)
      (min (M*n) ((2*Z.card+(m+s)*v)*ShortBound.unit) + (2*s-1)*b*ShortBound.unit) +
        s*g*ShortBound.unit := by
  by_cases hh : ∀ x, (column G d x).card ≤ b+s*v
  · have hh' := Nat.mul_le_mul_right ShortBound.unit (h.small_columns hg hh)
    rw [add_mul] at hh'
    exact hh'.trans (Nat.add_le_add_right (le_max_left ..) _)
  push Not at hh
  obtain ⟨x,hx⟩ := hh
  have hr := Nat.mul_le_mul_right ShortBound.unit (h.fan_remainder hg hv hw hx)
  have ht := he x
  have hu := Nat.mul_le_mul_right ShortBound.unit (h.column_cap hv hm x)
  have ha := congrArg (fun a => a*ShortBound.unit) (card_sdiff_add_card_eq_card (column_sub G d x))
  rw [add_mul] at ha hr
  omega

end CloseRows
end
end Conjectures.Erdos272

