module

public import Conjectures.Erdos272.WideColumn

/-! Counting the dominant residue by fringe labels and reserving a label on other rows. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace CloseRows
variable {Z : Block} {v g : ℕ}

theorem Batch.other_columns {V : Block} {j : ℕ} (h : Batch n k s d Z G)
    (hg : ∀ z, (fans G z).card ≤ g) (hc : ∀ x, (column G d x).card ≤ b)
    (hv : ∀ S ∈ G, (fringe S \ V).card ≤ j)
    (hno : ∀ S ∈ G, ∀ y ∈ core S, y ∉ V) :
    G.card ≤ (2*j+1)*b+s*g := by
  let contact := fun S T : Block => charge (fringe S \ V) (core T) 1
  let same := fun S T : Block => if T ∈ column G d (lo (core S)) then 1 else 0
  let common := fun S T : Block => charge (fringe S) (fringe T) 1
  have hb (S : Block) (hs : S ∈ G) (T : Block) (ht : T ∈ G) :
      1 ≤ same S T + contact S T + contact T S + common S T := by
    obtain ⟨y,hy,hy'⟩ := h.good.hits hs ht (h.ne hs)
    by_cases ha : y ∈ core S
    · by_cases hr : y ∈ core T
      · have hu : S ∈ column G d (lo (core S)) := mem_column.mpr ⟨hs,by simp⟩
        have hv := h.core_inter ht hu hr ha
        simp only [same,ite_eq_left hv]
        omega
      have hu : 1 ≤ contact T S := charge_hit (mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨hy',hr⟩,hno S hs y ha⟩) ha 1
      omega
    have hu : y ∈ fringe S := mem_sdiff.mpr ⟨hy,ha⟩
    by_cases hr : y ∈ core T
    · have : 1 ≤ contact S T := charge_hit (mem_sdiff.mpr ⟨hu,hno T ht y hr⟩) hr 1
      omega
    have : 1 ≤ common S T := charge_hit hu (mem_sdiff.mpr ⟨hy',hr⟩) 1
    omega
  have h₁ (S : Block) (_ : S ∈ G) : ∑ T ∈ G, same S T ≤ b := by
    simpa [same,inter_eq_right.mpr (column_sub G d (lo (core S)))] using hc (lo (core S))
  have h₂ (S : Block) (hs : S ∈ G) : ∑ T ∈ G, contact S T ≤ j*b := by
    apply le_trans _ (Nat.mul_le_mul_right b (hv S hs))
    apply charge_sum (V:=core) (W:=fun _ => 1)
    intro y _
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (card_le_card (show here G core y ⊆ column G d y from
        fun _ hT => h.entry (mem_filter.mp hT).1 (mem_filter.mp hT).2)).trans (hc _)
  have h₃ (S : Block) (hs : S ∈ G) : ∑ T ∈ G, common S T ≤ s*g := by
    simpa only [one_mul] using (shared_bound (fringe S) hg 1).trans
      (Nat.mul_le_mul_right _ (h.count hs))
  by_cases hm : 0 < G.card
  · have ht := sum_le_sum (s:=G) (fun S hs => sum_le_sum (hb S hs))
    simp only [sum_add_distrib] at ht
    rw [sum_comm (f:=fun S T => contact T S)] at ht
    have hj := ht.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (sum_le_sum h₁)
      (sum_le_sum h₂)) (sum_le_sum h₂)) (sum_le_sum h₃))
    simp only [sum_const,smul_eq_mul,mul_one] at hj
    apply Nat.le_of_mul_le_mul_left _ hm
    nlinarith only [hj]
  omega

theorem Batch.column_labels (h : Batch n k s d Z G)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v) (x : ℤ) :
    (column G d x).card ≤ Z.card*v := by
  apply le_trans _ (touch_card (hv x) Z)
  apply card_le_card
  intro S hs
  have hS := column_sub _ _ _ hs
  obtain ⟨z,hz⟩ := card_pos.mp (h.positive hS)
  exact mem_filter.mpr ⟨hs,z,h.labels hS hz,hz⟩

theorem Batch.column_remainder (h : Batch n k s d Z G)
    (hg : ∀ z, (fans G z).card ≤ g)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ b)
    (hc : (b+s)*v < (column G d x).card) :
    (G \ column G d x).card ≤ (2*s-1)*(b*v)+s*g := by
  let H := G \ column G d x
  have hs : H ⊆ G := sdiff_subset
  have hg' (z : ℤ) : (fans H z).card ≤ g :=
    (card_le_card (filter_subset_filter _ hs)).trans (hg z)
  have hj (S : Block) (hS : S ∈ H) :
      (fringe S \ stripe n d x).card ≤ s-1 := by
    obtain ⟨z,hz,hz'⟩ := h.force hv hw (hs hS) (mem_sdiff.mp hS).2 hc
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
  exact (h.sub hs).other_columns hg' (h.other hv hw hc) hj hno

theorem Batch.cheaper_max (h : Batch n k s d Z G)
    (hg : ∀ z, (fans G z).card ≤ g)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ b) :
    G.card ≤ max ((2*s+1)*((b+s)*v))
      (min (Z.card*v) (2*Z.card+(b+s)*v) + (2*s-1)*(b*v)) + s*g := by
  by_cases hh : ∀ x, (column G d x).card ≤ (b+s)*v
  · exact (h.small_columns hg hh).trans (Nat.add_le_add_right (le_max_left ..) _)
  push Not at hh
  obtain ⟨x,hx⟩ := hh
  have hr := h.column_remainder hg hv hw hx
  have ht := h.column_labels hv x
  have hu := h.column_cap hv hw x
  have he := card_sdiff_add_card_eq_card (column_sub G d x)
  omega

theorem Batch.cheaper (h : Batch n k s d Z G)
    (hg : ∀ z, (fans G z).card ≤ g)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ b) :
    G.card ≤ Z.card*v + s*g + (2*s+1)*((b+s)*v) := by
  have hr := h.cheaper_max hg hv hw
  have ht := Nat.mul_le_mul (by omega : 2*s-1 ≤ 2*s+1)
    (Nat.mul_le_mul_right v (Nat.le_add_right b s))
  omega


end CloseRows


end
end Conjectures.Erdos272
