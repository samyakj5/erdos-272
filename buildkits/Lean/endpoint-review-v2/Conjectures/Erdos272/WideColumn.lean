module

public import Conjectures.Erdos272.FringeColumns

/-! One large residue class is controlled by the last starting core. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace CloseRows
variable {Z : Block} {v g : ℕ}

/-- Discard same-residue fringe hits. In what remains choose the latest
left endpoint. It is common to every remaining core apart from rows
that share a fringe point with this chosen row. -/
theorem Batch.column_cap (h : Batch n k s d Z G)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ b) (x : ℤ) :
    (column G d x).card ≤ 2*Z.card+(b+s)*v := by
  let H := column G d x
  let E := Z ∩ stripe n d x
  let V := H \ touch H E
  have hp : V ⊆ H := sdiff_subset
  have hs : V ⊆ G := hp.trans (column_sub ..)
  have he : (touch H E).card ≤ b*v := (touch_card (hv x) E).trans (Nat.mul_le_mul_right _ (hw x))
  have hh : V.card + (touch H E).card = H.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  have ha : V.card ≤ 2*Z.card+s*v := by
    by_cases hn : V.Nonempty
    · obtain ⟨S,hu,hu'⟩ := exists_max_image V (fun S => lo (core S)) hn
      let W := fringe S
      have hw : W.card ≤ s := h.count (hs hu)
      have h₀ : (touch H W).card ≤ s*v :=
        (touch_card (hv x) W).trans (Nat.mul_le_mul_right v hw)
      let c := lo (core S)
      have h₁ : (here G core c).card ≤ 2*Z.card := by
        have e : ∀ S ∈ here G core c, 1 ≤ f S := fun _ he => h.positive (mem_filter.mp he).1
        exact (by simpa using sum_le_sum e : (here G core c).card ≤
          ∑ S ∈ here G core c, f S).trans (h.at_core c)
      apply le_trans _ (Nat.add_le_add h₁ h₀)
      apply count_union
      intro U hU
      by_cases hq : U ∈ touch H W
      · exact .inr hq
      have meet (P : Block) (hP : P ∈ V) (hr : fringe P ⊆ W) :
          ∃ y ∈ core P, y ∈ core U := by
        obtain ⟨y,hy,hy'⟩ := h.good.hits (hs hP) (hs hU) (h.ne (hs hP))
        have hyU : y ∈ core U := by
          by_contra he
          have hz : y ∈ fringe U := mem_sdiff.mpr ⟨hy',he⟩
          by_cases hP' : y ∈ core P
          · exact (mem_sdiff.mp hU).2 (mem_filter.mpr ⟨hp hU,y,mem_inter.mpr
              ⟨h.labels (hs hU) hz,h.in_stripe (hp hP) hP'⟩,hz⟩)
          exact hq (mem_filter.mpr ⟨hp hU,y,hr (mem_sdiff.mpr ⟨hy,hP'⟩),hz⟩)
        refine ⟨y,?_,hyU⟩
        by_contra he
        have hz : y ∈ fringe P := mem_sdiff.mpr ⟨hy,he⟩
        exact (mem_sdiff.mp hP).2 (mem_filter.mpr ⟨hp hP,y,mem_inter.mpr
          ⟨h.labels (hs hP) hz,h.in_stripe (hp hU) hyU⟩,hz⟩)
      obtain ⟨y,hy,hy'⟩ := meet S hu Subset.rfl
      exact .inl (mem_filter.mpr ⟨hs hU,h.first (hs hU) (hs hu) hy' hy (hu' U hU)⟩)
    simp [not_nonempty_iff_eq_empty.mp hn]
  change H.card ≤ _
  rw [add_mul]
  omega


theorem Batch.small_columns (h : Batch n k s d Z G)
    (hg : ∀ z, (fans G z).card ≤ g) (hc : ∀ x, (column G d x).card ≤ b) :
    G.card ≤ (2*s+1)*b+s*g := by
  let contact := fun S T : Block => charge (fringe S) (core T) 1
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
      have hu : 1 ≤ contact T S := charge_hit (mem_sdiff.mpr ⟨hy',hr⟩) ha 1
      omega
    have hu : y ∈ fringe S := mem_sdiff.mpr ⟨hy,ha⟩
    by_cases hr : y ∈ core T
    · have : 1 ≤ contact S T := charge_hit hu hr 1
      omega
    have : 1 ≤ common S T := charge_hit hu (mem_sdiff.mpr ⟨hy',hr⟩) 1
    omega
  have h₁ (S : Block) (_ : S ∈ G) : ∑ T ∈ G, same S T ≤ b := by
    simpa [same,inter_eq_right.mpr (column_sub G d (lo (core S)))] using hc (lo (core S))
  have h₂ (S : Block) (hs : S ∈ G) : ∑ T ∈ G, contact S T ≤ s*b := by
    apply le_trans _ (Nat.mul_le_mul_right b (h.count hs))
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

theorem Batch.linear (h : Batch n k s d Z G)
    (hg : ∀ z, (fans G z).card ≤ g)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ b) :
    G.card ≤ 2*Z.card + (2*s+2)*((b+s)*v) + s*g := by
  by_cases hh : ∀ x, (column G d x).card ≤ (b+s)*v
  · have he := h.small_columns hg hh
    nlinarith only [he,Nat.zero_le Z.card,Nat.zero_le ((b+s)*v)]
  push Not at hh
  obtain ⟨x,hx⟩ := hh
  have ho := h.other hv hw hx
  have hg' (z : ℤ) : (fans (G \ column G d x) z).card ≤ g :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hg z)
  have ht := (h.sub (show G \ column G d x ⊆ G from sdiff_subset)).small_columns hg' ho
  have hu := h.column_cap hv hw x
  have he := card_sdiff_add_card_eq_card (column_sub G d x)
  nlinarith only [he,ht,hu,Nat.mul_le_mul_left (2*s+1) (Nat.mul_le_mul_right v (Nat.le_add_right b s))]

end CloseRows

end
end Conjectures.Erdos272
