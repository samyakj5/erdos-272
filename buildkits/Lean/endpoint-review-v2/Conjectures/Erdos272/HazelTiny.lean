module

public import Conjectures.Erdos272.AcornBridge
public import Conjectures.Erdos272.DescentLower

/-! Two close common points give a private point in a crooked row, recursively.
Only points outside the common core have to be charged. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped Classical

namespace PairRay
variable {x y : ℤ} {n : ℕ} {F : Family} {S Z : Block}

theorem near_bad (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) (hle : y ≤ x+2)
    (hbad : ¬ AP (reach S x y)) : y = x+2 ∧ x+1 ∈ S := by
  obtain ⟨d,hd⟩ := leastJoin.exists_of_mem hx hy
  obtain ⟨z,hz,r,hr,_⟩ := bad_point hx hy hd.1 hbad
  have hne : d ≠ r := by rintro rfl; exact hz hr.last
  have hsmall {e : ℕ} (h : joins S x y e) : 0 < e ∧ e ≤ (y-x).natAbs := by
    refine ⟨join_pos h, Nat.le_of_dvd (by omega) ?_⟩
    obtain ⟨_,_,hl,ha,hb⟩ := h
    exact Int.natCast_dvd.mp (hl.divides ha hb)
  have h1 := hsmall hd.1
  have h2 := hsmall hr.join
  refine ⟨by omega,?_⟩
  have hj : joins S x y 1 := by
    rcases (show d = 1 ∨ r = 1 by omega) with h | h
    · exact h ▸ hd.1
    · exact h ▸ hr.join
  obtain ⟨_,hs,hl,ha,hb⟩ := hj
  simpa using hs (hl.next ha hb hlt)

theorem near_private (hf : Good F) (hc : ∀ T ∈ F, ¬ AP T)
    (hx : Star F x) (hy : Star F y) (hlt : x < y) (hle : y ≤ x+2)
    (hm : F.Nonempty) :
    ∃ S ∈ F, ∃ z ∈ S, ∀ T ∈ F, z ∈ T → S = T := by
  have aux {a b : ℤ} (ha : Star F a) (hb : Star F b) {S : Block} (hS : S ∈ F)
      (hap : AP (reach S a b)) : ∃ z ∈ S, ∀ T ∈ F, z ∈ T → S = T := by
    obtain ⟨z,hz,hn⟩ : ∃ z ∈ S, ¬ Spans S a b z := by
      by_contra! h
      have he : reach S a b = S := filter_true_of_mem h
      exact hc S hS (he ▸ hap)
    exact ⟨z,hz,fun _ ht hz' => hf.unique hS ht (ha hS) (hb hS) hz (ha ht) (hb ht) hz' hn⟩
  by_cases hbad : ∀ S ∈ F, ¬ AP (reach S x y)
  · have hmid : Star F (x+1) := fun S hs =>
      (near_bad (hx hs) (hy hs) hlt hle (hbad S hs)).2
    obtain ⟨S,hs⟩ := hm
    refine ⟨S,hs,aux hx hmid hs ?_⟩
    by_contra h
    have := (near_bad (hx hs) (hmid hs) (by omega) (by omega) h).1
    omega
  push Not at hbad
  obtain ⟨S,hs,ha⟩ := hbad
  exact ⟨S,hs,aux hx hy hs ha⟩

theorem near_count (hf : Good F) (hc : ∀ T ∈ F, ¬ AP T)
    (hx : Star F x) (hy : Star F y) (hlt : x < y) (hle : y ≤ x+2)
    (hz : ∀ T ∈ F, ∀ z ∈ T, z ∈ Z ∨ Star F z) : F.card ≤ Z.card + 1 := by
  induction F using Finset.strongInductionOn generalizing Z with
  | _ F ih =>
    by_cases hm : F.card ≤ 1
    · omega
    obtain ⟨S,hS,z,hzs,hpriv⟩ := near_private hf hc hx hy hlt hle (card_pos.mp (by omega))
    have hzZ : z ∈ Z := by
      rcases hz S hS z hzs with h|h
      · exact h
      obtain ⟨T,hT⟩ := (card_pos.mp (show 0 < (F.erase S).card by
        rw [card_erase_of_mem hS]; omega))
      obtain ⟨hts,ht⟩ := mem_erase.mp hT
      exact (hts (hpriv T ht (h ht)).symm).elim
    have hsub := erase_subset S F
    have hz' : ∀ T ∈ F.erase S, ∀ w ∈ T, w ∈ Z.erase z ∨ Star (F.erase S) w := by
      intro T ht w hw
      obtain ⟨hne,ht⟩ := mem_erase.mp ht
      rcases hz T ht w hw with h|h
      · refine Or.inl (mem_erase.mpr ⟨?_,h⟩)
        rintro rfl
        exact hne (hpriv T ht hw).symm
      · exact Or.inr fun _ h' => h (hsub h')
    have hi := ih (F.erase S) (erase_ssubset hS) (hf.sub hsub)
      (fun T ht => hc T (hsub ht)) (fun _ ht => hx (hsub ht)) (fun _ ht => hy (hsub ht)) hz'
    rw [card_erase_of_mem hS,card_erase_of_mem hzZ] at hi
    have := card_pos.mpr (show Z.Nonempty from ⟨z,hzZ⟩)
    omega

theorem close_pair (hs : S ⊆ board n) (hc : n/3+1 < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y ≤ x+2 := by
  by_contra! h
  have ht : S.card ≤ (Icc (0:ℤ) (n/3)).card := by
    apply card_le_card_of_injOn (fun a : ℤ => (a-1)/3)
    · intro a ha
      have := mem_board.mp (hs ha)
      apply mem_Icc.mpr
      change 0 ≤ (a-1)/3 ∧ (a-1)/3 ≤ (n:ℤ)/3
      omega
    · intro a ha b hb he
      change (a-1)/3 = (b-1)/3 at he
      have := h a ha b hb
      have := h b hb a ha
      omega
  rw [Int.card_Icc] at ht
  omega

end PairRay

namespace WorstPoint
variable {n : ℕ} {F : Family} {c : ℤ} {B : Block}

theorem Witness.many_tiny (h : Witness F n c B) (hl : 2 < B.card)
    (ht : n/3 + 1 < (tiny F).card) : (tiny F).card + (gaps F c).card ≤ n + 1 := by
  have hs : tiny F ⊆ tiny (through F c) := by
    intro S hS
    obtain ⟨hS,ht⟩ := mem_tiny.mp hS
    have hc : c ∈ S := by
      by_contra h'
      exact hl.not_ge ((h.lower _ (mem_avoids.mpr ⟨hS,h'⟩)).trans ht)
    exact mem_tiny.mpr ⟨mem_through.mpr ⟨hS,hc⟩,ht⟩
  have hh := (card_le_card hs).trans (tiny_count h.good h.inside (through_sub F c)
    (star_through F c))
  have hv : available F c n ⊆ board n := filter_subset ..
  obtain ⟨x,hx,y,hy,hlt,hle⟩ := PairRay.close_pair hv (lt_of_lt_of_le ht hh)
  have hg : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
  have hu {a : ℤ} (ha : a ∈ available F c n) : Star (gaps F c) a :=
    fun _ hs => (mem_available.mp ha).2 _ (mem_crooked.mp hs).1
  have hb : ∀ T ∈ gaps F c, ∀ z ∈ T, z ∈ board n \ available F c n ∨ Star (gaps F c) z := by
    intro T ht z hz
    by_cases ha : z ∈ available F c n
    · exact Or.inr (hu ha)
    · exact Or.inl (mem_sdiff.mpr ⟨h.inside (hg ht) hz,ha⟩)
  have hi := PairRay.near_count (h.good.sub hg) (fun _ hs => (mem_crooked.mp hs).2)
    (hu hx) (hu hy) hlt hle hb
  rw [card_sdiff_of_subset hv,card_board] at hi
  have := (card_le_card hv).trans_eq (card_board n)
  omega
end WorstPoint
end
end Conjectures.Erdos272
