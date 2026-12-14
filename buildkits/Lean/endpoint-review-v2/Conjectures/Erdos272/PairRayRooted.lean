module

public import Conjectures.Erdos272.PairRayFixed

/-! Rooted crooked members are charged by the first point in which they meet an avoider. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z t : ℤ} {d e g r p q u v : ℕ} {S T U P Q : Block} {F G : Family}


variable {A B : Block} {n : ℕ} {c : ℤ}

theorem first_hit (hf : Good F) (hs : Star F c) (hc : c ∉ A)
    (hn : ∀ S ∈ F, ¬ AP S) (ha : ∀ S ∈ F, ∀ z ∈ S, z ≠ c → z ∈ A)
    (hb : B ⊆ A) (hit : ∀ S ∈ F, ∃ z ∈ B, z ∈ S) :
    F.card + (A.card-B.card).choose 2 ≤ A.card.choose 2 := by
  induction B using Finset.induction_on generalizing F A with
  | empty =>
    have he : F = ∅ := eq_empty_iff_forall_notMem.mpr fun S hS => by
      obtain ⟨z,hz,-⟩ := hit S hS
      exact notMem_empty z hz
    simp [he]
  | @insert x B hx ih =>
    have hxa := hb (mem_insert_self x B)
    have hxc : c ≠ x := fun h => hc (h ▸ hxa)
    have ht := through_sub F x
    have hv := avoids_sub F x
    have h1 : (through F x).card ≤ (A.erase x).card := by
      apply fixed_off_board (hf.sub ht) (hs.sub ht) (star_through F x) hxc
        (fun S hS => hn S (ht hS))
      intro S hS z hz hzc hzx
      exact mem_erase.mpr ⟨hzx,ha S (ht hS) z hz hzc⟩
    have h2 : (avoids F x).card + ((A.erase x).card-B.card).choose 2 ≤
        (A.erase x).card.choose 2 := by
      apply ih (hf.sub hv) (hs.sub hv) (fun e => hc (mem_erase.mp e).2)
        (fun S hS => hn S (hv hS))
      · intro S hS z hz hzc
        have hzx : z ≠ x := by rintro rfl; exact (mem_avoids.mp hS).2 hz
        exact mem_erase.mpr ⟨hzx,ha S (hv hS) z hz hzc⟩
      · intro z hz
        have hzx : z ≠ x := by rintro rfl; exact hx hz
        exact mem_erase.mpr ⟨hzx,hb (mem_insert_of_mem hz)⟩
      · intro S hS
        obtain ⟨z,hz,hS'⟩ := hit S (hv hS)
        rcases mem_insert.mp hz with rfl | h
        · exact ((mem_avoids.mp hS).2 hS').elim
        exact ⟨z,h,hS'⟩
    have h3 : A.card = (A.erase x).card+1 := (card_erase_add_one hxa).symm
    have h4 := split_through F x
    rw [h3,card_insert_of_notMem hx,Nat.add_sub_add_right,Nat.choose_succ_succ,Nat.choose_one_right]
    change _ ≤ (A.erase x).card + (A.erase x).card.choose 2
    omega

theorem rooted (hf : Good F) (hb : Inside n F) (hc : c ∈ board n) (hB : B ∈ avoids F c) :
    (crooked (through F c)).card + (n-1-B.card).choose 2 ≤ (n-1).choose 2 := by
  have hs : crooked (through F c) ⊆ through F c := filter_subset ..
  have ht := hs.trans (through_sub F c)
  have hsub : B ⊆ (board n).erase c := by
    intro z hz
    have hzc : z ≠ c := by rintro rfl; exact (mem_avoids.mp hB).2 hz
    exact mem_erase.mpr ⟨hzc,hb (avoids_sub _ _ hB) hz⟩
  have hit : ∀ S ∈ crooked (through F c), ∃ z ∈ B, z ∈ S := by
    intro S hS
    have hne : B ≠ S := by rintro rfl; exact (mem_avoids.mp hB).2 (star_through F c (hs hS))
    exact hf.meets (avoids_sub _ _ hB) (ht hS) hne
  have h1 := first_hit (hf.sub ht) ((star_through F c).sub hs) (notMem_erase c (board n))
    (fun _ hS => (mem_crooked.mp hS).2)
    (fun _ hS _ hz hzc => mem_erase.mpr ⟨hzc,hb (ht hS) hz⟩) hsub hit
  rwa [card_erase_of_mem hc,card_board] at h1

end PairRay

end
end Conjectures.Erdos272
