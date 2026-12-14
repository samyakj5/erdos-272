module

public import Conjectures.Erdos272.Season

/-! It suffices to retain a prescribed number of points of each core in a common window. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Trestle
open Holes CloseRows Atoll
open scoped Classical
set_option maxHeartbeats 1200000
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a b c r : ℤ} {A F G : Family} {S T Z V U P Q : Block}

theorem trim_loss (hp : Line P d) (i : ℕ) :
    (P ∩ V).card ≤ (trim P d i ∩ V).card+i := by
  have he := trim_size hp i
  have ht : trim P d i ⊆ P := filter_subset ..
  have hh := card_sdiff_add_card_eq_card ht
  have hsub : (P ∩ V) \ (trim P d i ∩ V) ⊆ P \ trim P d i := by
    intro x hx
    simp only [mem_sdiff,mem_inter] at hx ⊢
    exact ⟨hx.1.1,fun hs => hx.2 ⟨hs,hx.1.2⟩⟩
  have hc := card_le_card hsub
  have hw := card_sdiff_add_card_eq_card (inter_subset_inter ht (Subset.rfl : V ⊆ V))
  omega

theorem higher (h : Batch n k s d Z G) (hV : ∀ S ∈ F, k-s ≤ (core S ∩ V).card) (hf : F ⊆ G)
    (hg : ∀ S ∈ F, ∀ T ∈ F, (d:ℤ) ∣ lo (core T)-lo (core S)) (hn : (fans F z).Nonempty) :
    (fans F z).card * (k-s-1) + 1 ≤ V.card + pen s d := by
  let W := fans F z
  obtain ⟨S,hS,hmin⟩ := exists_min_image W (fun T => lo (core T)) hn
  have hb (T) (ht : T ∈ W) := hf (mem_filter.mp ht).1
  have hm (T) (ht : T ∈ W) : k-s ≤ (core T).card := by
    have := h.size (hb T ht)
    have hh : (fringe T).card ≤ s := h.count (hb T ht)
    have := core_card T
    omega
  have hu := hV S (mem_filter.mp hS).1
  let pick (T : Block) := fine d s z T ∩ V
  have he : ∑ T ∈ W.erase S, (pick T).card ≤ (V \ core S).card := by
    apply count_disjoint pick
    · intro T ht x hx
      obtain ⟨hneq,hT⟩ := mem_erase.mp ht
      obtain ⟨hx,hVx⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨hVx,fun hxs => hneq ?_⟩
      exact (preserve h (hb S hS) (hb T hT) (mem_filter.mp hS).2
        (mem_filter.mp hT).2 (hmin T hT) hxs hx).symm
    intro T ht U hu y hy hy'
    have hy := (mem_inter.mp hy).1
    have hy' := (mem_inter.mp hy').1
    have hT := (mem_erase.mp ht).2
    have hU := (mem_erase.mp hu).2
    rcases le_total (lo (core T)) (lo (core U)) with e|e
    · exact preserve h (hb T hT) (hb U hU) (mem_filter.mp hT).2 (mem_filter.mp hU).2 e
        (fine_sub d s z T hy) hy'
    exact (preserve h (hb U hU) (hb T hT) (mem_filter.mp hU).2 (mem_filter.mp hT).2 e
      (fine_sub d s z U hy') hy).symm
  let bad := fun T => refines s d = true ∧ nearHead d s z T
  have hw : ((W.erase S).filter bad).card*s ≤ pen s d := by
    unfold pen
    split
    next hr =>
      apply le_trans _ (one_mul s).le
      apply Nat.mul_le_mul_right
      apply card_le_one.mpr
      intro T ht U hu
      have hT := (mem_erase.mp (mem_filter.mp ht).1).2
      have hU := (mem_erase.mp (mem_filter.mp hu).1).2
      exact head_unique h (hb T hT) (hb U hU) (mem_filter.mp hT).2 (mem_filter.mp hU).2
        (hg _ (mem_filter.mp hT).1 _ (mem_filter.mp hU).1)
        (mem_filter.mp ht).2.2 (mem_filter.mp hu).2.2
    next hr => simp [bad,hr]
  have hh (T) (ht : T ∈ W.erase S) :
      k-s-1 ≤ (pick T).card + if bad T then s else 0 := by
    have hT := (mem_erase.mp ht).2
    have hcut := hV T (mem_filter.mp hT).1
    dsimp only [pick,bad,fine]
    split
    · have he := trim_loss (V:=V) (h.line (hb T hT)) (f T+1)
      have : f T ≤ s := h.count (hb T hT)
      unfold short
      omega
    have := trim_loss (V:=V) (h.line (hb T hT)) 1
    have := hm T hT
    omega
  have hv := sum_le_sum hh
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hv
  replace hv := hv.trans (Nat.add_le_add he hw)
  have hw' := card_sdiff_add_card_inter V (core S)
  rw [inter_comm] at hw'
  have := hm S hS
  have := h.long
  change W.card * _ + _ ≤ _
  rw [← card_erase_add_one hS,add_mul,one_mul]
  omega


end ShortBound.Trestle
end
end Conjectures.Erdos272
