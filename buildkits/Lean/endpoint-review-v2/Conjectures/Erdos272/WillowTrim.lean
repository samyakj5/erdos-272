module

public import Conjectures.Erdos272.WillowTables

/-! Restrict steps outside the reserve estimate. Remove their long rows before the weighted estimate. -/
@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Willow
open WorstPoint ReserveGrid Dominant
variable {F : Family} {n d : ℕ} {c : ℤ} {B : Block}

def chargeSum (n : ℕ) := ∑ d ∈ Icc 11 28, capacity 15 ((n-1)/d)
def checkSum : ℕ → Bool
  | 0 => true
  | j+1 => decide (chargeSum (369+j) ≤ 4*1100) && checkSum j

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
theorem checked : checkSum 31 = true := by decide +kernel

theorem sum_le (hl : 369 ≤ n) (hu : n ≤ 399) : chargeSum n ≤ 4*1100 := by
  have aux {j : ℕ} (hc : checkSum j = true) (h : n < 369+j) : chargeSum n ≤ 4*1100 := by
    induction j with
    | zero => omega
    | succ j ih =>
      simp only [checkSum,Bool.and_eq_true] at hc
      by_cases he : n = 369+j
      · subst n; exact of_decide_eq_true hc.1
      exact ih hc.2 (by omega)
  exact aux checked (by omega)

set_option maxHeartbeats 6800000 in
theorem trimmed (w : Witness F n c B) (hl : 369 ≤ n) (hu : n ≤ 399) (hh : 15 ≤ B.card) :
    20*(crooked (through F c)).card + 23*(regular F).card + (ordinary F).card ≤
      20*(n-1).choose 2 + 37*n + plus 10 + 23*1100 := by
  let E := (Icc 11 28).biUnion (longProgressions F 15)
  let G := F \ E
  have sub : G ⊆ F := sdiff_subset
  have hE : E.card ≤ 1100 := by
    have he : 4*E.card ≤ chargeSum n := by
      apply (Nat.mul_le_mul_left 4 card_biUnion_le).trans
      rw [mul_sum]
      exact sum_le_sum (fun d hd => step_capacity w (by decide) (by have := (mem_Icc.mp hd).1;omega))
    have := sum_le hl hu
    omega
  have mode : ∀ S ∈ E, AP S ∧ 11 ≤ step S := by
    intro S hs
    obtain ⟨d,hd,hr⟩ := mem_biUnion.mp hs
    obtain ⟨hr,he⟩ := mem_byStep.mp (mem_filter.mp hr).1
    exact ⟨(mem_regular.mp hr).2.1,he.symm ▸ (mem_Icc.mp hd).1⟩
  have hold : Limited G c 10 := by
    intro S hs
    obtain ⟨hr,hc⟩ := mem_avoids.mp hs
    obtain ⟨hs,hap,h3⟩ := mem_regular.mp hr
    have hr' := mem_regular.mpr ⟨sub hs,hap,h3⟩
    have ht := hh.trans (w.lower S (mem_avoids.mpr ⟨sub hs,hc⟩))
    have hlim := limited w.inside w.lower (by omega) S (mem_avoids.mpr ⟨hr',hc⟩)
    have hmax : (n-1)/(B.card-1) ≤ 28 := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      omega
    by_contra! he
    apply (mem_sdiff.mp hs).2
    exact mem_biUnion.mpr ⟨step S,mem_Icc.mpr ⟨by omega,by omega⟩,mem_filter.mpr
      ⟨mem_byStep.mpr ⟨hr',rfl⟩,ht⟩⟩
  have hr := Rate23.weightedA (w.good.sub sub) (w.inside.sub sub) w.point (by omega) (by omega)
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
  unfold plus
  omega

def smallSum (n : ℕ) := ∑ d ∈ Icc 11 28, capacity 33 ((n-1)/d)
def smCheckSum : ℕ → Bool
  | 0 => true
  | j+1 => decide (smallSum (369+j) ≤ 4*20) && smCheckSum j

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
theorem smChecked : smCheckSum 31 = true := by decide +kernel

theorem smSum_le (hl : 369 ≤ n) (hu : n ≤ 399) : smallSum n ≤ 4*20 := by
  have aux {j : ℕ} (hc : smCheckSum j = true) (h : n < 369+j) : smallSum n ≤ 4*20 := by
    induction j with
    | zero => omega
    | succ j ih =>
      simp only [smCheckSum,Bool.and_eq_true] at hc
      by_cases he : n = 369+j
      · subst n; exact of_decide_eq_true hc.1
      exact ih hc.2 (by omega)
  exact aux smChecked (by omega)

set_option maxHeartbeats 6800000 in
theorem smallTrim (w : Witness F n c B) (hl : 369 ≤ n) (hu : n ≤ 399) (hh : 33 ≤ B.card) :
    20*(crooked (through F c)).card + 23*(regular F).card + (ordinary F).card ≤
      20*(n-1).choose 2 + 37*n + plus 10 + 23*20 := by
  let E := (Icc 11 28).biUnion (longProgressions F 33)
  let G := F \ E
  have sub : G ⊆ F := sdiff_subset
  have hE : E.card ≤ 20 := by
    have he : 4*E.card ≤ smallSum n := by
      apply (Nat.mul_le_mul_left 4 card_biUnion_le).trans
      rw [mul_sum]
      exact sum_le_sum (fun d hd => step_capacity w (by decide) (by have := (mem_Icc.mp hd).1;omega))
    have := smSum_le hl hu
    omega
  have mode : ∀ S ∈ E, AP S ∧ 11 ≤ step S := by
    intro S hs
    obtain ⟨d,hd,hr⟩ := mem_biUnion.mp hs
    obtain ⟨hr,he⟩ := mem_byStep.mp (mem_filter.mp hr).1
    exact ⟨(mem_regular.mp hr).2.1,he.symm ▸ (mem_Icc.mp hd).1⟩
  have hold : Limited G c 10 := by
    intro S hs
    obtain ⟨hr,hc⟩ := mem_avoids.mp hs
    obtain ⟨hs,hap,h3⟩ := mem_regular.mp hr
    have hr' := mem_regular.mpr ⟨sub hs,hap,h3⟩
    have ht := hh.trans (w.lower S (mem_avoids.mpr ⟨sub hs,hc⟩))
    have hlim := limited w.inside w.lower (by omega) S (mem_avoids.mpr ⟨hr',hc⟩)
    have hmax : (n-1)/(B.card-1) ≤ 28 := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      omega
    by_contra! he
    apply (mem_sdiff.mp hs).2
    exact mem_biUnion.mpr ⟨step S,mem_Icc.mpr ⟨by omega,by omega⟩,mem_filter.mpr
      ⟨mem_byStep.mpr ⟨hr',rfl⟩,ht⟩⟩
  have hr := Rate23.weightedA (w.good.sub sub) (w.inside.sub sub) w.point (by omega) (by omega)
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
  unfold plus
  omega

end Willow
end
end Conjectures.Erdos272

