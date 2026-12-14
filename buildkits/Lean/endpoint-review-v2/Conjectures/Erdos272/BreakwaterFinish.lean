module

public import Conjectures.Erdos272.ShoreFinish
public import Conjectures.Erdos272.BayLightChain
public import Conjectures.Erdos272.GulfLightChain
public import Conjectures.Erdos272.SealLightChain

/-! Combine all three small-member counts with the nearly uniform alternative. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint

set_option maxHeartbeats 2200000 in
theorem Second.breakwater_of
    (upperL10 : ShortBound.BayLightRange.Section 35 0 300 368 10 10)
    (upperL11 : ShortBound.BayLightRange.Section 34 0 336 368 11 11)
    (lowerL11 : ShortBound.GulfLightRange.Section 34 0 318 335 11 11)
    (baseL11 : ShortBound.SealLightRange.Section 34 0 300 317 11 11)
    (upperL12 : ShortBound.BayLightRange.Section 33 0 316 368 12 12)
    (lowerL12 : ShortBound.GulfLightRange.Section 33 0 300 315 12 12)
    (upperL13 : ShortBound.BayLightRange.Section 32 0 316 368 13 13)
    (lowerL13 : ShortBound.GulfLightRange.Section 32 0 300 315 13 13)
    (upperL14 : ShortBound.BayLightRange.Section 29 0 316 368 14 14)
    (lowerL14 : ShortBound.GulfLightRange.Section 29 0 300 315 14 14)
    (upperL15 : ShortBound.BayLightRange.Section 28 0 300 368 15 15)
    (shoreS10 : ShortBound.ShoalCheck.Section true 35 0 300 368 10 10)
    (shoreS11 : ShortBound.ShoalCheck.Section true 34 0 300 368 11 11)
    (shoreS12 : ShortBound.ShoalCheck.Section true 33 0 300 368 12 12)
    (shoreS13 : ShortBound.ShoalCheck.Section true 32 0 300 368 13 13)
    (shoreS14 : ShortBound.ShoalCheck.Section true 29 0 300 368 14 14)
    (shoreS15 : ShortBound.ShoalCheck.Section true 28 0 300 368 15 15)
    {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 300 ≤ n) (hM : n ≤ 368) (hk : Y.card ≤ B.card)
    (hy : 10 ≤ Y.card) (hu : Y.card ≤ 15)
    (hh : B.card ≤ 45) (h₁₄ : 14 ≤ Y.card → B.card ≤ 43)
    (z : F.card ≤ szabo n ∨ (Gram.Case false F n Y.card ∧ Y.card ≤ 15 ∧
      (Dawn.lower F Y.card).card ≤ Y.card ∧ ¬Dawn.FarPair F Y.card)) : F.card ≤ szabo n := by
  rcases z with z|⟨_,_,hf,_⟩
  · exact z
  rcases ShortBound.Bar.divide h r (by omega) (by omega) with ⟨ha,hshort⟩|ha
  · have hs : ShortBound.LagoonShift.Support false F Y.card 1 := fun _ => hshort
    by_cases h10 : Y.card ≤ 10
    · exact upperL10 h r ha hs hf hk (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
    by_cases h11 : Y.card ≤ 11
    · by_cases h317 : n ≤ 317
      · exact baseL11 h r ha hs hf hk (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
      by_cases h335 : n ≤ 335
      · exact lowerL11 h r ha hs hf hk (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
      exact upperL11 h r ha hs hf hk (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
    by_cases h12 : Y.card ≤ 12
    · by_cases h315 : n ≤ 315
      · exact lowerL12 h r ha hs hf hk (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
      exact upperL12 h r ha hs hf hk (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
    by_cases h13 : Y.card ≤ 13
    · by_cases h315 : n ≤ 315
      · exact lowerL13 h r ha hs hf hk (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
      exact upperL13 h r ha hs hf hk (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
    by_cases h14 : Y.card ≤ 14
    · by_cases h315 : n ≤ 315
      · exact lowerL14 h r ha hs hf hk (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
      exact upperL14 h r ha hs hf hk (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
    exact upperL15 h r ha hs hf hk (by omega) (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
  have hs : ShortBound.LagoonShift.Support true F Y.card 1 := by intro he; contradiction
  by_cases he : Y.card ≤ 10
  · exact shoreS10 h r ha hs hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases he : Y.card ≤ 11
  · exact shoreS11 h r ha hs hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases he : Y.card ≤ 12
  · exact shoreS12 h r ha hs hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases he : Y.card ≤ 13
  · exact shoreS13 h r ha hs hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases he : Y.card ≤ 14
  · exact shoreS14 h r ha hs hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  exact shoreS15 h r ha hs hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)

end WorstPoint

end
end Conjectures.Erdos272
