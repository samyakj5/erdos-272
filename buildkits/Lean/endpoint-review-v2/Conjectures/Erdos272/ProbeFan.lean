module

public import Conjectures.Erdos272.CoreProbe

/-! Reserve the full first core for a repeated fringe label. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace CloseRows

variable {Z V : Block} {Q i : ℕ}

theorem Batch.preserve (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ G)
    (hz : z ∈ fringe S) (hz' : z ∈ fringe T)
    (hl : lo (core S) ≤ lo (core T)) (hx : x ∈ core S) (hx' : x ∈ short d T) : S = T := by
  apply Eq.symm
  refine trim_disjoint h.good ht hs (core_longest (h.ne ht)) (h.line ht) (h.line hs)
    (Nat.lt_succ_self (f T)) hz' (mem_sdiff.mp hz).1 (core_sub _) hx' ?_
  exact mem_trim.mpr ⟨hx, le_trans (add_le_add_left hl _) (mem_trim.mp hx').2⟩

theorem Batch.full_fan (h : Batch n k s d Z G) (hV : ∀ S ∈ F, core S ⊆ V) (hf : F ⊆ G)
    (hn : (fans F z).Nonempty) :
    (fans F z).card * length k s + (s+1) ≤ V.card := by
  let W := fans F z
  obtain ⟨S,hS,hmin⟩ := exists_min_image W (fun T => lo (core T)) hn
  have hsg := hf (mem_filter.mp hS).1
  have hu := hV S (mem_filter.mp hS).1
  have he : (W.erase S).card * length k s ≤ (V \ core S).card := by
    apply count_pack (short d)
    · intro T ht x hx
      obtain ⟨hneq,hT⟩ := mem_erase.mp ht
      refine mem_sdiff.mpr ⟨hV T (mem_filter.mp hT).1 (short_sub d T hx),fun hxs => hneq ?_⟩
      exact (h.preserve hsg (hf (mem_filter.mp hT).1) (mem_filter.mp hS).2
        (mem_filter.mp hT).2 (hmin T hT) hxs hx).symm
    · intro T ht U hu y hy hy'
      obtain ⟨ht,hz⟩ := mem_filter.mp (mem_erase.mp ht).2
      obtain ⟨hu,hz'⟩ := mem_filter.mp (mem_erase.mp hu).2
      exact h.exclusive (hf ht) (hf hu) hz hz' hy hy'
    exact fun _ ht => h.cropped (hf (mem_filter.mp (mem_erase.mp ht).2).1)
  have hlen : length k s + (s+1) ≤ (core S).card := by
    have := h.size hsg
    have hh : (fringe S).card ≤ s := h.count hsg
    have := h.long
    have := core_card S
    unfold length
    omega
  have hv := card_sdiff_add_card_eq_card hu
  change W.card * _ + _ ≤ _
  rw [← card_erase_add_one hS,add_mul,one_mul]
  omega

theorem Batch.fan_rate (h : Batch n k s d Z G) (hi : i*n ≤ Q*d) (hp : 0 < i) (x z : ℤ) :
    (fans (column G d x) z).card ≤ (Q-s*i)/(i*length k s) := by
  have ha : 0 < length k s := by unfold length; have := h.long; omega
  by_cases hn : (fans (column G d x) z).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  have hm := h.full_fan (V:=stripe n d x) (fun _ => h.in_stripe) (column_sub ..) hn
  have hh := (Nat.mul_le_mul_right d hm).trans (stripe_bound n h.step_pos x)
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  apply Nat.le_sub_of_add_le
  apply ShortBound.mul_cancel h.step_pos
  nlinarith only [hi,Nat.mul_le_mul_left i hh]

end CloseRows
end
end Conjectures.Erdos272

