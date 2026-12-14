module

public import Conjectures.Erdos272.ParityDense

/-! Pairwise intervals and a common point from the three-set test. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace PairRay

variable {S T U A B : Block} {n : ℕ} {F : Family} {x c : ℤ}

set_option maxHeartbeats 1500000

theorem seventy (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 6 ≤ n) (h : ∀ ⦃S⦄, S ∈ avoids F c → 7*n+4 < 10*S.card) :
    F.card ≤ szabo n := by
  by_contra! hbad
  have many : 3 ≤ (avoids F c).card := by
    have := gap_many hf hb hc hbad
    omega
  have hi : Inside n (avoids F c) := hb.sub (avoids_sub ..)
  have hg : Good (avoids F c) := hf.sub (avoids_sub ..)
  have trace : ∀ ⦃S⦄, S ∈ avoids F c → ∀ ⦃T⦄, T ∈ avoids F c → S ≠ T → Line (S ∩ T) 1 := by
    intro S hs T ht hst
    obtain ⟨U,hu,hus,hut⟩ : ∃ U ∈ avoids F c, U ≠ S ∧ U ≠ T := by
      have hw : ((avoids F c).erase S).card ≥ 2 := by rw [card_erase_of_mem hs]; omega
      obtain ⟨U,hu,hu'⟩ := exists_mem_ne hw T
      exact ⟨U,(mem_erase.mp hu).2,(mem_erase.mp hu).1,hu'⟩
    rcases Dense.span (hi hs) (hi ht) (h hs) (h ht) (hg hs ht hst) with h1|h2
    · exact h1
    rcases Dense.span (hi hu) (hi ht) (h hu) (h ht) (hg hu ht hut) with h3|h3
    · rcases Dense.span (hi hu) (hi hs) (h hu) (h hs) (hg hu hs hus) with h4|h4
      · have h5 := Dense.join (hi hu) (hi hs) (hi ht) (h hu) (h hs) (h ht)
        rw [inter_comm U T] at h3
        rw [inter_comm U S] at h4
        have hl := h4.inter h3 (card_pos.mp (by omega))
        have := h2.dvd_of_subset hl (fun _ hy =>
          mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hy).1).1,(mem_inter.mp (mem_inter.mp hy).2).1⟩) h5
        norm_num at this
      rw [inter_comm S T] at h2
      exact (Dense.impossible hn (hi hs) (hi ht) (hi hu) (h hs) (h ht) (h hu) h2 h4 (hg ht hu hut.symm)).elim
    exact (Dense.impossible hn (hi ht) (hi hs) (hi hu) (h ht) (h hs) (h hu) h2 h3 (hg hs hu hus.symm)).elim
  obtain ⟨I,hi'⟩ := card_pos.mp (show 0 < (avoids F c).card by omega)
  have hne : ((avoids F c).erase I).Nonempty := by rw [← card_pos,card_erase_of_mem hi']; omega
  obtain ⟨S,hs,hgreat⟩ := exists_max_image ((avoids F c).erase I) (fun T => lo (T ∩ I)) hne
  obtain ⟨hsi,hs'⟩ := mem_erase.mp hs
  apply hbad.not_ge
  apply interval_avoiders (p := lo (S ∩ I)) hf hb hc _ trace
  intro T ht
  by_cases he : T = I
  · subst T; exact (mem_inter.mp (lo_mem (trace hs' hi' hsi).ne)).2
  have hJ := Dense.join (hi hi') (hi hs') (hi ht) (h hi') (h hs') (h ht)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((S ∩ I) ∩ (T ∩ I)).card by omega)
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  apply inter_subset_left (s₂ := I)
  rw [(trace ht hi' he).interval]
  exact mem_Icc.mpr ⟨hgreat T (mem_erase.mpr ⟨he,ht⟩),(lo_le xa).trans (le_hi xb)⟩

end PairRay
end
end Conjectures.Erdos272
