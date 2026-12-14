module

public import Conjectures.Erdos272.PairRayGateAccount

/-! The sharp bound for avoiders having a common point and pairwise interval intersections. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


variable {n : ℕ} {c p : ℤ} {S T : Block} {F : Family}

theorem GatePay.Common.bound (h : GatePay.Common F n c p) (hf : Good F)
    (hs : 2 ≤ (avoids F c).card) : F.card ≤ szabo n := by
  have hn := hs.trans (card_le_card (avoids_sub F c))
  have hq := GatePay.rooted hf h.inside h.centre hn
  have hb := h.avoid_pay hs
  have hh := holes_card F c n
  have ht := split_through F c
  have h1 := base_decomp h.centre
  unfold szabo
  omega

namespace PairRay

theorem interval_avoiders (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hp : Star (avoids F c) p)
    (hi : ∀ ⦃S⦄, S ∈ avoids F c → ∀ ⦃T⦄, T ∈ avoids F c → S ≠ T → Line (S ∩ T) 1) :
    F.card ≤ n.choose 2 + 1 + (n-1)/4 := by
  change F.card ≤ szabo n
  by_contra! hn
  have hs : 2 ≤ (avoids F c).card := by have := gap_many hf hb hc hn; omega
  obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (avoids F c).card by omega)
  have hpb := hb (avoids_sub _ _ hB) (hp hB)
  have hpc : p ≠ c := by rintro rfl; exact (mem_avoids.mp hB).2 (hp hB)
  apply hn.not_ge
  rcases lt_or_gt_of_ne hpc with hl|hl
  · have h' : GatePay.Common (reflect n F) n (mirror n c) (mirror n p) := by
      refine ⟨mirror_board.mpr hc,mirror_board.mpr hpb,by unfold mirror; omega,hb.reverse,?_,?_⟩
      · rw [avoids_reverse]
        exact hp.reverse n
      · intro S hS T hT hne
        rw [avoids_reverse,mem_reflect] at hS hT
        have hne' := fun he => hne (Function.LeftInverse.injective (reflected_reflected n) he)
        simpa [reflected_inter] using (hi hS hT hne').reverse n
    have hs' : 2 ≤ (avoids (reflect n F) (mirror n c)).card := by
      rwa [avoids_reverse,reflect_card]
    simpa using h'.bound (hf.reverse n) hs'
  exact (show GatePay.Common F n c p from ⟨hc,hpb,hl,hb,hp,hi⟩).bound hf hs

theorem three_quarters_meet (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hs : S ∈ avoids F c) (ht : T ∈ avoids F c) (hne : S ≠ T)
    (h : 3*n ≤ 2*(S.card + T.card)) :
    Line (S ∩ T) 1 ∧ (n : ℤ)/2 + 1 ∈ S ∩ T := by
  obtain ⟨hs,hsc⟩ := mem_avoids.mp hs
  obtain ⟨ht,htc⟩ := mem_avoids.mp ht
  have hu : S ∪ T ⊆ (board n).erase c := by
    intro x hx
    refine mem_erase.mpr ⟨?_,union_subset (hb hs) (hb ht) hx⟩
    rintro rfl
    exact (mem_union.mp hx).elim hsc htc
  have hv := card_le_card hu
  rw [card_erase_of_mem hc,card_board] at hv
  have he := card_union_add_card_inter S T
  have hx : n+2 ≤ 2*(S ∩ T).card := by have := mem_board.mp hc; omega
  obtain ⟨d,hd⟩ := hf hs ht hne
  have h1 := hd.bounds (inter_subset_left.trans (hb hs))
  have hp := hd.pos
  have de : d = 1 := by
    by_contra hn'
    have := Nat.mul_le_mul_left ((S ∩ T).card-1) (show 2 ≤ d by omega)
    omega
  subst d
  refine ⟨hd,?_⟩
  have hw := hd.width
  simp only [Nat.cast_one,mul_one] at hw
  rw [hd.interval,mem_Icc]
  omega

/-- Only the sum of the two smallest avoider sizes matters. -/
theorem three_quarters_pairs (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (h : ∀ ⦃S⦄, S ∈ avoids F c → ∀ ⦃T⦄, T ∈ avoids F c → S ≠ T →
      3*n ≤ 2*(S.card + T.card)) :
    F.card ≤ n.choose 2 + 1 + (n-1)/4 := by
  by_contra! hn
  have hs : 2 ≤ (avoids F c).card := by
    have := gap_many hf hb hc (show szabo n < F.card from hn)
    omega
  apply hn.not_ge
  apply interval_avoiders (p := (n:ℤ)/2+1) hf hb hc
  · intro S hS
    obtain ⟨T,hT,hne⟩ := exists_mem_ne hs S
    exact (mem_inter.mp (three_quarters_meet hf hb hc hS hT hne.symm (h hS hT hne.symm)).2).1
  · intro S hS T hT hne
    exact (three_quarters_meet hf hb hc hS hT hne (h hS hT hne)).1

theorem three_quarters (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (h : ∀ ⦃S⦄, S ∈ avoids F c → 3*n ≤ 4*S.card) :
    F.card ≤ n.choose 2 + 1 + (n-1)/4 := by
  apply three_quarters_pairs hf hb hc
  intro S hS T hT _
  have := h hS
  have := h hT
  omega

end PairRay

end
end Conjectures.Erdos272
