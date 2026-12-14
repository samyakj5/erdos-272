module

public import Conjectures.Erdos272.TwoTails

/-! A common fringe point forces disjoint cropped progressions, with a row-dependent crop. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace CloseRows

open Holes
variable {Z V : Block} {r : ℕ}

def f (S : Block) := (fringe S).card
def short (d : ℕ) (S : Block) := trim (core S) d (f S+1)
def tail (d : ℕ) (S : Block) := core S \ short d S
def length (k s : ℕ) := k-2*s-1

structure Batch (n k s d : ℕ) (Z : Block) (G : Family) : Prop where
  good : Good G
  inside : Inside n G
  long : 3*s+2 ≤ k
  step_pos : 0 < d
  size : ∀ ⦃S⦄, S ∈ G → k ≤ S.card
  line : ∀ ⦃S⦄, S ∈ G → Line (core S) d
  count : ∀ ⦃S⦄, S ∈ G → f S ≤ s
  positive : ∀ ⦃S⦄, S ∈ G → 0 < f S
  labels : ∀ ⦃S⦄, S ∈ G → fringe S ⊆ Z

theorem Batch.sub (h : Batch n k s d Z G) (hi : F ⊆ G) :
    Batch n k s d Z F :=
  ⟨h.good.sub hi,h.inside.sub hi,h.long,h.step_pos,fun _ hs => h.size (hi hs),
    fun _ hs => h.line (hi hs),fun _ hs => h.count (hi hs),fun _ hs => h.positive (hi hs),
    fun _ hs => h.labels (hi hs)⟩

theorem Batch.ne (h : Batch n k s d Z G) (hs : S ∈ G) : S.Nonempty :=
  card_pos.mp (by have := h.long; have := h.size hs; omega)

theorem Batch.core_size (h : Batch n k s d Z G) (hs : S ∈ G) :
    2*s+2 ≤ (core S).card := by
  have := h.size hs
  have := h.long
  have := h.count hs
  unfold f at this
  have := core_card S
  omega

theorem short_sub (d : ℕ) (S : Block) : short d S ⊆ core S := filter_subset ..

theorem Batch.cropped (h : Batch n k s d Z G) (hs : S ∈ G) :
    length k s ≤ (short d S).card := by
  have hw := trim_size (h.line hs) (f S+1)
  have hc : (core S).card + f S = S.card := core_card S
  have := h.size hs
  have := h.count hs
  unfold short length
  omega

theorem Batch.tail_card (h : Batch n k s d Z G) (hs : S ∈ G) :
    (tail d S).card ≤ f S+1 := by
  rw [tail,card_sdiff_of_subset (short_sub ..)]
  exact Nat.sub_le_iff_le_add'.mpr (trim_size (h.line hs) _)

theorem shrink (hx : x ∈ short d S) (hr : r ≤ f S + 1) :
    x ∈ trim (core S) d r := by
  obtain ⟨hx,hl⟩ := mem_trim.mp hx
  exact mem_trim.mpr ⟨hx,le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr hr) (Int.natCast_nonneg d)) _) hl⟩

theorem Batch.exclusive (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ G)
    (hz : z ∈ fringe S) (hz' : z ∈ fringe T) (hx : x ∈ short d S) (hx' : x ∈ short d T) :
    S = T := by
  rcases le_total (f S) (f T) with he|he
  · exact trim_disjoint h.good hs ht (core_longest (h.ne hs)) (h.line hs) (h.line ht)
      (Nat.lt_succ_self (f S)) hz (mem_sdiff.mp hz').1 (core_sub _)
      hx (shrink hx' (Nat.succ_le_succ he))
  exact (trim_disjoint h.good ht hs (core_longest (h.ne ht)) (h.line ht) (h.line hs)
    (Nat.lt_succ_self (f T)) hz' (mem_sdiff.mp hz).1 (core_sub _)
    hx' (shrink hx (Nat.succ_le_succ he))).symm

def fans (G : Family) (z : ℤ) := G.filter fun S => z ∈ fringe S

theorem Batch.fan (h : Batch n k s d Z G) (hV : ∀ S ∈ F, core S ⊆ V) (hf : F ⊆ G)
    (z : ℤ) : (fans F z).card * length k s ≤ V.card := by
  apply count_pack (short d)
  · intro S hs
    exact (short_sub ..).trans (hV S (mem_filter.mp hs).1)
  · intro S hs T ht x hx hx'
    obtain ⟨hs,hz⟩ := mem_filter.mp hs
    obtain ⟨ht,hz'⟩ := mem_filter.mp ht
    exact h.exclusive (hf hs) (hf ht) hz hz' hx hx'
  exact fun _ hs => h.cropped (hf (mem_filter.mp hs).1)

theorem Batch.all_fan (h : Batch n k s d Z G) (z : ℤ) :
    (fans G z).card * length k s ≤ n :=
  (h.fan (V:=board n) (fun S hs => (core_sub S).trans (h.inside hs)) Subset.rfl z).trans_eq
    (card_board n)

def here (G : Family) (P : Block → Block) (x : ℤ) := G.filter fun S => x ∈ P S

theorem Batch.at_short (h : Batch n k s d Z G) (x : ℤ) :
    ∑ S ∈ here G (short d) x, f S ≤ Z.card := by
  apply count_disjoint fringe
  · exact fun _ hs => h.labels (mem_filter.mp hs).1
  intro S hs T ht z hz hz'
  exact h.exclusive (mem_filter.mp hs).1 (mem_filter.mp ht).1 hz hz'
    (mem_filter.mp hs).2 (mem_filter.mp ht).2


theorem Batch.split (h : Batch n k s d Z G) (hs : S ∈ G) (hx : x ∈ core S) :
    x ∈ short d S ∨ x+((s:ℤ)+1)*d ∈ short d S := by
  by_cases hx' : x ∈ short d S
  · exact .inl hx'
  right
  have hl := h.line hs
  have hd := h.step_pos
  have hm := h.count hs
  have hn : x < lo (core S)+((f S:ℤ)+1)*d := by
    apply lt_of_not_ge
    intro hi
    exact hx' (mem_trim.mpr ⟨hx,by push_cast; exact hi⟩)
  have hx₀ := lo_le hx
  have hq : x ≤ lo (core S)+(s:ℤ)*d := by
    obtain ⟨i,hi⟩ := hl.divides (lo_mem hl.ne) hx
    have hi' : i ≤ f S := by
      by_contra! hu
      have hv := mul_le_mul_of_nonneg_left (show (f S:ℤ)+1 ≤ i by omega) (Int.natCast_nonneg d)
      nlinarith only [hi,hv,hn]
    have hv := mul_le_mul_of_nonneg_left (show i ≤ (s:ℤ) by omega) (Int.natCast_nonneg d)
    nlinarith only [hi,hv]
  have hh := h.core_size hs
  have hu := mul_le_mul_of_nonneg_right
    (show (s:ℤ) + (s+1) ≤ ((core S).card:ℤ)-1 by omega) (Int.natCast_nonneg d)
  apply mem_trim.mpr
  constructor
  · apply hl.fills hx (hi_mem hl.ne)
    · exact le_add_of_nonneg_right (by positivity)
    · nlinarith only [hu,hq,hl.width]
    · rw [add_sub_cancel_left]; exact dvd_mul_left .. 
  push_cast
  exact add_le_add hx₀ (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg d))

theorem Batch.at_core (h : Batch n k s d Z G) (x : ℤ) :
    ∑ S ∈ here G core x, f S ≤ 2*Z.card := by
  let y := x+((s:ℤ)+1)*d
  have hs : here G core x ⊆ here G (short d) x ∪ here G (short d) y := by
    intro S hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    rcases h.split hs hx with hx'|hy
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,hx'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hs,hy⟩)
  have hw := sum_le_sum_of_subset (f:=f) hs
  have hh := sum_union_inter (s₁:=here G (short d) x) (s₂:=here G (short d) y) (f:=f)
  have := h.at_short x
  have := h.at_short y
  omega

theorem Batch.first (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ G)
    (hx : x ∈ core S) (hy : x ∈ core T) (ho : lo (core S) ≤ lo (core T)) :
    lo (core T) ∈ core S := by
  have hl := h.line ht
  have hr := h.line hs
  exact hr.fills (lo_mem hr.ne) hx ho (lo_le hy)
    (by
      have hu := dvd_sub (hr.divides (lo_mem hr.ne) hx) (hl.divides (lo_mem hl.ne) hy)
      rwa [show x-lo (core S)-(x-lo (core T))=lo (core T)-lo (core S) by ring] at hu)

end CloseRows

end
end Conjectures.Erdos272
