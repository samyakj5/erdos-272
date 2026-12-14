module

public import Conjectures.Erdos272.ShoreJoin

/-! Reduction to the remaining case with few small members. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint
open scoped Classical

private theorem far_short {n : ℕ} {F : Family} {c : ℤ} {B : Block} {k : ℕ}
    (h : Witness F n c B) (hk : 4 ≤ k) (z : Dawn.FarPair F k) :
    ShortBound.Bar.Short F k 2 := by
  obtain ⟨S,hS,T,hT,hi⟩ := z
  obtain ⟨hS,hs⟩ := mem_filter.mp hS
  obtain ⟨hT,ht⟩ := mem_filter.mp hT
  by_cases hs' : S.card ≤ k-2
  · exact .inl ⟨S,hS,hs'⟩
  by_cases ht' : T.card ≤ k-2
  · exact .inl ⟨T,hT,ht'⟩
  obtain ⟨x,hx,hx'⟩ := h.good.hits hS hT (h.good.ne h.many hS)
  have hj : 1 ≤ (S ∩ T).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩
  exact .inr ⟨S,hS,T,hT,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
theorem Second.shore_of
    (shoreR10 : ShortBound.CanalCheck.Section true 35 0 300 368 10 10)
    (shoreR11 : ShortBound.CanalCheck.Section true 34 0 300 368 11 11)
    (shoreR12 : ShortBound.CanalCheck.Section true 33 0 300 368 12 12)
    (shoreR13 : ShortBound.CanalCheck.Section true 32 0 300 368 13 13)
    (shoreR14 : ShortBound.CanalCheck.Section true 29 0 300 368 14 14)
    (shoreR15 : ShortBound.CanalCheck.Section true 28 0 300 368 15 15)
    (shoreD10 : ShortBound.CanalCheck.Section false 35 0 300 368 10 10)
    (shoreD11 : ShortBound.CanalCheck.Section false 34 0 300 368 11 11)
    (shoreD12 : ShortBound.CanalCheck.Section false 33 0 300 368 12 12)
    (shoreD13 : ShortBound.CanalCheck.Section false 32 0 300 368 13 13)
    (shoreD14 : ShortBound.CanalCheck.Section false 29 0 300 368 14 14)
    (shoreD15 : ShortBound.CanalCheck.Section false 28 0 300 368 15 15)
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
    (hh : B.card ≤ 45) (h₁₄ : 14 ≤ Y.card → B.card ≤ 43) :
    F.card ≤ szabo n ∨ (Gram.Case false F n Y.card ∧ Y.card ≤ 15 ∧
      (Dawn.lower F Y.card).card ≤ Y.card ∧ ¬Dawn.FarPair F Y.card) := by
  rcases ShortBound.Bar.divide h r (by omega) (by omega) with ⟨ha,_⟩|ha
  · by_cases hz : Dawn.FarPair F Y.card
    · left
      have hs : ShortBound.LagoonShift.Support false F Y.card 2 :=
        fun _ => far_short h (by omega) hz
      by_cases he : Y.card ≤ 10
      · exact shoreR10 h r ha hs hz hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
      by_cases he : Y.card ≤ 11
      · exact shoreR11 h r ha hs hz hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
      by_cases he : Y.card ≤ 12
      · exact shoreR12 h r ha hs hz hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
      by_cases he : Y.card ≤ 13
      · exact shoreR13 h r ha hs hz hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
      by_cases he : Y.card ≤ 14
      · exact shoreR14 h r ha hs hz hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
      exact shoreR15 h r ha hs hz hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases hd : (Dawn.lower F Y.card).card ≤ Y.card
    · exact .inr ⟨ha,hu,hd,hz⟩
    replace hd := lt_of_not_ge hd
    left
    have hs : ShortBound.LagoonShift.Support false F Y.card 2 :=
      fun _ => ShortBound.Bar.dense h (by omega) hd
    by_cases he : Y.card ≤ 10
    · exact shoreD10 h r ha hs ⟨hd,hz⟩ hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases he : Y.card ≤ 11
    · exact shoreD11 h r ha hs ⟨hd,hz⟩ hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases he : Y.card ≤ 12
    · exact shoreD12 h r ha hs ⟨hd,hz⟩ hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases he : Y.card ≤ 13
    · exact shoreD13 h r ha hs ⟨hd,hz⟩ hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases he : Y.card ≤ 14
    · exact shoreD14 h r ha hs ⟨hd,hz⟩ hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    exact shoreD15 h r ha hs ⟨hd,hz⟩ hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  left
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
