module

public import Lean272.PairContact

/-! Pair capacities imply the cyclic rank bounds for contact pricing. -/

@[expose] public section
namespace Conjectures.Erdos272.Middle.ContactCapacity
open Finset PairContact
noncomputable section
open scoped BigOperators Classical
set_option autoImplicit false

/-- Weighted first-hit induction, strengthening PairRay.first_hit.
At depth k the remaining board has lost k positions. Keep the original
two-point cap for every surviving class as well as the fixed-pair bound
on the current board. It suffices that the injective ranks start at k. -/
theorem weighted_first_hit {F : Family} {A B : Block} {c : ℤ} {k : ℕ}
    (W rank : ℤ → ℕ)
    (hf : Good F) (hs : Star F c) (hc : c ∉ A)
    (hn : ∀ S ∈ F, ¬ AP S) (ha : ∀ S ∈ F, ∀ z ∈ S, z ≠ c → z ∈ A)
    (hb : B ⊆ A) (hit : ∀ S ∈ F, ∃ z ∈ B, z ∈ S)
    (hcap : ∀ x ∈ B, (through F x).card + W x + 1 ≤ A.card + k)
    (hmin : ∀ x ∈ B, k ≤ rank x)
    (hinj : ∀ x ∈ B, ∀ y ∈ B, rank x = rank y → x = y) :
    F.card + (A.card - B.card).choose 2 + (∑ x ∈ B, (W x - rank x)) ≤ A.card.choose 2 := by
  induction B using Finset.strongInductionOn generalizing F A k with
  | _ B ih =>
    by_cases he : B.Nonempty
    · obtain ⟨x, hx, hfirst⟩ := exists_min_image B rank he
      have hxa := hb hx
      have hxc : c ≠ x := fun e => hc (e.symm ▸ hxa)
      have ht := through_sub F x
      have hv := avoids_sub F x
      have hfix : (through F x).card ≤ (A.erase x).card := by
        apply PairRay.fixed_off_board (hf.sub ht) (hs.sub ht) (star_through F x) hxc
          (fun S hS => hn S (ht hS))
        intro S hS z hz hzc hzx
        exact mem_erase.mpr ⟨hzx, ha S (ht hS) z hz hzc⟩
      have hA : A.card = (A.erase x).card + 1 := (card_erase_add_one hxa).symm
      have hB : B.card = (B.erase x).card + 1 := (card_erase_add_one hx).symm
      have hpay : (through F x).card + (W x - rank x) ≤ (A.erase x).card := by
        have hu := hcap x hx
        have hm := hmin x hx
        omega
      have htail : (avoids F x).card + ((A.erase x).card - (B.erase x).card).choose 2 +
          (∑ z ∈ B.erase x, (W z - rank z)) ≤ (A.erase x).card.choose 2 := by
        apply ih (B.erase x) (erase_ssubset hx) (k := k+1) (hf.sub hv) (hs.sub hv)
          (fun e => hc (mem_erase.mp e).2) (fun S hS => hn S (hv hS))
        · intro S hS z hz hzc
          have hzx : z ≠ x := by rintro rfl; exact (mem_avoids.mp hS).2 hz
          exact mem_erase.mpr ⟨hzx, ha S (hv hS) z hz hzc⟩
        · intro z hz
          exact mem_erase.mpr ⟨(mem_erase.mp hz).1, hb (mem_erase.mp hz).2⟩
        · intro S hS
          obtain ⟨z, hz, hz'⟩ := hit S (hv hS)
          have hzx : z ≠ x := by rintro rfl; exact (mem_avoids.mp hS).2 hz'
          exact ⟨z, mem_erase.mpr ⟨hzx, hz⟩, hz'⟩
        · intro z hz
          have hu := hcap z (mem_erase.mp hz).2
          have sub : through (avoids F x) z ⊆ through F z := by
            intro S hS
            exact mem_through.mpr ⟨hv (mem_through.mp hS).1, (mem_through.mp hS).2⟩
          have := card_le_card sub
          omega
        · intro z hz
          obtain ⟨hne, hz⟩ := mem_erase.mp hz
          have hm := hmin x hx
          have hl := hfirst z hz
          have hne' : rank z ≠ rank x := fun e => hne (hinj z hz x hx e)
          omega
        · intro z hz y hy
          exact hinj z (mem_erase.mp hz).2 y (mem_erase.mp hy).2
      have hsplit := split_through F x
      rw [← sum_erase_add B (fun z => W z - rank z) hx, hA, hB,
        Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.choose_one_right]
      change _ ≤ (A.erase x).card + (A.erase x).card.choose 2
      omega
    · have hF : F = ∅ := eq_empty_iff_forall_notMem.mpr fun S hS => by
        obtain ⟨x, hx, _⟩ := hit S hS
        exact he ⟨x, hx⟩
      simp [hF, not_nonempty_iff_eq_empty.mp he]

/-- The reduction from ordinary pair capacities to the star saving C.
The point price W x deducts from the two-point cap n - 2. -/
theorem cyclic_savings {F : Family} {n : ℕ} {B : Block} {c : ℤ}
    (wit : WorstPoint.Witness F n c B) (C : ℕ) (W : ℤ → ℕ)
    (cap : ∀ x ∈ B, (through (crooked (through F c)) x).card + W x + 2 ≤ n)
    (deficit : (n-1).choose 2 ≤ C + (crooked (through F c)).card + (n-1-B.card).choose 2) :
    ∃ rank : ℤ → ℕ, (∀ x ∈ B, rank x < B.card) ∧
      ∀ j ∈ range B.card, (∑ x ∈ B, (W x - rotate B.card (rank x) j)) ≤ C := by
  let rank := fun x : ℤ => (B.filter fun y => y < x).card
  have hlt : ∀ x ∈ B, rank x < B.card := by
    intro x hx
    apply card_lt_card
    exact (ssubset_iff_of_subset (filter_subset ..)).mpr
      ⟨x, hx, fun h => (lt_irrefl x) (mem_filter.mp h).2⟩
  have hmono (x y : ℤ) (hx : x ∈ B) (hxy : x < y) : rank x < rank y := by
    have sub : (B.filter fun z => z < x) ⊆ (B.filter fun z => z < y) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 hxy⟩
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨x, mem_filter.mpr ⟨hx, hxy⟩, fun h => (lt_irrefl x) (mem_filter.mp h).2⟩)
  refine ⟨rank, hlt, ?_⟩
  intro j hj
  rw [mem_range] at hj
  let r := fun x => rotate B.card (rank x) j
  have hi : ∀ x ∈ B, ∀ y ∈ B, r x = r y → x = y := by
    intro x hx y hy he
    have hx' := hlt x hx
    have hy' := hlt y hy
    have heq : rank x = rank y := by
      unfold r rotate at he
      split at he <;> split at he <;> omega
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim ((hmono x y hx h).ne heq)
    · exact h
    · exact False.elim ((hmono y x hy h).ne heq.symm)
  have hs : crooked (through F c) ⊆ through F c := filter_subset ..
  have ht := hs.trans (through_sub F c)
  obtain ⟨hB, hm⟩ := mem_avoids.mp wit.misses
  have sub : B ⊆ (board n).erase c := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => hm (e ▸ hx), wit.inside hB hx⟩
  have hh : ∀ S ∈ crooked (through F c), ∃ z ∈ B, z ∈ S :=
    fun _ hS => wit.good.hits hB (ht hS) (wit.good.ne wit.many hB)
  have hcap : ∀ x ∈ B, (through (crooked (through F c)) x).card + W x + 1 ≤
      ((board n).erase c).card + 0 := by
    intro x hx
    rw [card_erase_of_mem wit.point, card_board]
    have := cap x hx
    omega
  have h := weighted_first_hit W r (wit.good.sub ht) ((star_through F c).sub hs)
    (notMem_erase c (board n)) (fun S hS => (mem_crooked.mp hS).2)
    (fun _ hS _ hz hzc => mem_erase.mpr ⟨hzc, wit.inside (ht hS) hz⟩)
    sub hh hcap (fun _ _ => Nat.zero_le _) hi
  rw [card_erase_of_mem wit.point, card_board] at h
  change (∑ x ∈ B, (W x - r x)) ≤ C
  omega

/-- Closed point prices for the actual crooked star, once the pair
capacity estimates have supplied W. For the full contact inequality use
the three outputs of cyclic_savings directly as rank, ha and hsave. -/
theorem point_saving {F : Family} {n : ℕ} {B : Block} {c : ℤ}
    (wit : WorstPoint.Witness F n c B) (s C : ℕ) (W : ℤ → ℕ)
    (cap : ∀ x ∈ B, (through (crooked (through F c)) x).card + W x + 2 ≤ n)
    (deficit : (n-1).choose 2 ≤ C + (crooked (through F c)).card + (n-1-B.card).choose 2) :
    (∑ x ∈ B, price B.card s (W x)) ≤ s*C := by
  obtain ⟨rank, hlt, hsave⟩ := cyclic_savings wit C W cap deficit
  have htwo := wit.two
  exact contact_points B s C W rank (by omega) hlt hsave

end
end Conjectures.Erdos272.Middle.ContactCapacity
