module

public import Conjectures.Erdos272.CorePairs

/-! A large residue class forces a fringe in that class on every remaining row. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace CloseRows

open Holes
variable {Z V : Block} {v g : ℕ}

def stripe (n d : ℕ) (x : ℤ) := (board n).filter fun y => (d:ℤ) ∣ y-x
def column (G : Family) (d : ℕ) (x : ℤ) :=
  G.filter fun S => (d:ℤ) ∣ lo (core S) - x

theorem mem_stripe : y ∈ stripe n d x ↔ y ∈ board n ∧ (d:ℤ) ∣ y-x := mem_filter
theorem mem_column : S ∈ column G d x ↔ S ∈ G ∧ (d:ℤ) ∣ lo (core S)-x := mem_filter

theorem column_sub (G : Family) (d : ℕ) (x : ℤ) : column G d x ⊆ G := filter_subset ..

theorem two_divides (hx : (d:ℤ) ∣ x-z) (hy : (d:ℤ) ∣ y-z) : (d:ℤ) ∣ y-x := by
  simpa using dvd_sub hy hx

theorem across (hx : (d:ℤ) ∣ x-z) (hy : (d:ℤ) ∣ y-x) : (d:ℤ) ∣ y-z := by
  simpa using dvd_add hy hx

theorem stripe_grid (n d : ℕ) (x : ℤ) : SameGrid (stripe n d x) d :=
  fun _ _ hx hy => two_divides (mem_stripe.mp hx).2 (mem_stripe.mp hy).2

theorem stripe_bound (n : ℕ) (hd : 0 < d) (x : ℤ) :
    (stripe n d x).card*d ≤ n+d := by
  have h := count_residue (solid_board n) (stripe_grid n d x) (filter_subset ..) hd
  rwa [card_board] at h

theorem Batch.entry (h : Batch n k s d Z G) (hs : S ∈ G) (hx : x ∈ core S) :
    S ∈ column G d x :=
  mem_column.mpr ⟨hs,(h.line hs).divides hx (lo_mem (h.line hs).ne)⟩

theorem Batch.in_stripe (h : Batch n k s d Z G) (hs : S ∈ column G d x) :
    core S ⊆ stripe n d x := by
  obtain ⟨hs,hi⟩ := mem_column.mp hs
  intro y hy
  exact mem_stripe.mpr ⟨h.inside hs (core_sub _ hy),across hi
    ((h.line hs).divides (lo_mem (h.line hs).ne) hy)⟩

theorem Batch.core_inter (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ column G d x)
    (hx : y ∈ core S) (hy : y ∈ core T) : S ∈ column G d x :=
  mem_column.mpr ⟨hs,across (mem_stripe.mp (h.in_stripe ht hy)).2
    (mem_column.mp (h.entry hs hx)).2⟩

theorem Batch.column_fan (h : Batch n k s d Z G) (x z : ℤ) :
    (fans (column G d x) z).card * length k s * d ≤ n+d :=
  (Nat.mul_le_mul_right _ (h.fan (V:=stripe n d x)
    (fun _ => h.in_stripe) (column_sub ..) z)).trans (stripe_bound n h.step_pos x)

def touch (G : Family) (V : Block) := G.filter fun S => ∃ z ∈ V, z ∈ fringe S

theorem touch_card (hf : ∀ z, (fans F z).card ≤ v) (V : Block) : (touch F V).card ≤ V.card*v := by
  apply count_cover_le (fans F) _ v (fun z _ => hf z)
  intro S hs
  obtain ⟨hs,z,hz,hz'⟩ := mem_filter.mp hs
  exact ⟨z,hz,mem_filter.mpr ⟨hs,hz'⟩⟩

theorem on_grid (h : Batch n k s d Z G) (hs : S ∈ G) :
    (Z ∩ core S) ⊆ Z ∩ stripe n d (lo (core S)) :=
  inter_subset_inter Subset.rfl (h.in_stripe (x:=lo (core S))
    (mem_column.mpr ⟨hs,by simp⟩))

theorem Batch.force (h : Batch n k s d Z G)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ b)
    (hs : S ∈ G) (ho : S ∉ column G d x) (hc : (b+s)*v < (column G d x).card) :
    ∃ z ∈ Z ∩ stripe n d x, z ∈ fringe S := by
  by_contra hq
  let E := (Z ∩ core S) ∪ fringe S
  have he : E.card ≤ b+s :=
    (card_union_le ..).trans (Nat.add_le_add ((card_le_card (on_grid h hs)).trans (hw _)) (h.count hs))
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
  exact hc.not_ge ((card_le_card hh).trans ((touch_card (hv x) E).trans
    (Nat.mul_le_mul_right v he)))

theorem Batch.other (h : Batch n k s d Z G)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ b)
    (hc : (b+s)*v < (column G d x).card) (y : ℤ) :
    (column (G \ column G d x) d y).card ≤ b*v := by
  have hs : column (G \ column G d x) d y ⊆ touch (column G d y) (Z ∩ stripe n d x) := by
    intro T ht
    obtain ⟨ht,hd⟩ := mem_column.mp ht
    obtain ⟨ht,he⟩ := mem_sdiff.mp ht
    exact mem_filter.mpr ⟨mem_column.mpr ⟨ht,hd⟩,h.force hv hw ht he hc⟩
  exact (card_le_card hs).trans ((touch_card (hv y) _).trans (Nat.mul_le_mul_right _ (hw x)))

end CloseRows

end
end Conjectures.Erdos272
