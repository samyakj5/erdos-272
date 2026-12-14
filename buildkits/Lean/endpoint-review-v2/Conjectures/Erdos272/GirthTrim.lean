module

public import Conjectures.Erdos272.GirthTables

/-! Only two extra grids can carry a long avoider. Remove their long rows before the weighted estimate. -/
@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Girth
open WorstPoint ReserveGrid Dominant
variable {F : Family} {n d : ℕ} {c : ℤ} {B : Block}

theorem thirteen (w : Witness F n c B) (hu : n ≤ 499) (hd : 13 ≤ d) :
    (longProgressions F 35 d).card ≤ 15 := by
  have h := step_capacity w (by decide : 2 ≤ (35:ℕ)) (by omega : 0 < d)
  have hl : (n-1)/d ≤ 38 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  unfold capacity at h
  have ha := Nat.mul_le_mul (show 2*((n-1)/d+2-35) ≤ 10 by omega)
    (show (n-1)/d+3-35 ≤ 6 by omega)
  split_ifs at h <;> omega

set_option maxHeartbeats 3200000 in
theorem trimmed (w : Witness F n c B) (hl : 450 ≤ n) (hu : n ≤ 499) (hh : 35 ≤ B.card) :
    20*(crooked (through F c)).card + 21*(regular F).card + 3*(ordinary F).card ≤
      20*(n-1).choose 2 + 11*n + highFee 12 + 21*30 := by
  let E := longProgressions F 35 13 ∪ longProgressions F 35 14
  let G := F \ E
  have sub : G ⊆ F := sdiff_subset
  have hE : E.card ≤ 30 := by
    have h1 := thirteen w hu (by decide : 13 ≤ (13:ℕ))
    have h2 := thirteen w hu (by decide : 13 ≤ (14:ℕ))
    exact (card_union_le ..).trans (by omega)
  have mode : ∀ S ∈ E, AP S ∧ (step S = 13 ∨ step S = 14) := by
    intro S hs
    rcases mem_union.mp hs with ht | ht
    · obtain ⟨hr,he⟩ := mem_byStep.mp (mem_filter.mp ht).1
      exact ⟨(mem_regular.mp hr).2.1,.inl he⟩
    obtain ⟨hr,he⟩ := mem_byStep.mp (mem_filter.mp ht).1
    exact ⟨(mem_regular.mp hr).2.1,.inr he⟩
  have hold : Limited G c 12 := by
    intro S hs
    obtain ⟨hr,hc⟩ := mem_avoids.mp hs
    obtain ⟨hs,hap,h3⟩ := mem_regular.mp hr
    have hr' := mem_regular.mpr ⟨sub hs,hap,h3⟩
    have ht := hh.trans (w.lower S (mem_avoids.mpr ⟨sub hs,hc⟩))
    have hlim := limited w.inside w.lower (by omega) S (mem_avoids.mpr ⟨hr',hc⟩)
    have hmax : (n-1)/(B.card-1) ≤ 14 := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      omega
    by_contra! he
    apply (mem_sdiff.mp hs).2
    rcases (show step S = 13 ∨ step S = 14 by omega) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_byStep.mpr ⟨hr',h⟩,ht⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_byStep.mpr ⟨hr',h⟩,ht⟩)
  have hr := weighted_girth (w.good.sub sub) (w.inside.sub sub) w.point (by omega) (by omega)
    (by omega) (by omega) hold
  have hR : (crooked (through F c)).card ≤ (crooked (through G c)).card := by
    apply card_le_card
    intro S hs
    obtain ⟨hS,ha⟩ := mem_crooked.mp hs
    obtain ⟨hF,hc⟩ := mem_through.mp hS
    exact mem_crooked.mpr ⟨mem_through.mpr ⟨mem_sdiff.mpr ⟨hF,fun e => ha (mode _ e).1⟩,hc⟩,ha⟩
  have hO : (ordinary F).card ≤ (ordinary G).card := by
    apply card_le_card
    intro S hs
    obtain ⟨hS,he⟩ := mem_byStep.mp hs
    obtain ⟨hF,hp⟩ := mem_regular.mp hS
    have h' : S ∉ E := by intro h; have := (mode S h).2;omega
    exact mem_byStep.mpr ⟨mem_regular.mpr ⟨mem_sdiff.mpr ⟨hF,h'⟩,hp⟩,he⟩
  have hA : (regular F).card ≤ (regular G).card + E.card := by
    apply count_union
    intro S hs
    obtain ⟨hS,ha⟩ := mem_regular.mp hs
    by_cases he : S ∈ E
    · exact .inr he
    exact .inl (mem_regular.mpr ⟨mem_sdiff.mpr ⟨hS,he⟩,ha⟩)
  unfold highFee
  omega

end Girth
end
end Conjectures.Erdos272
