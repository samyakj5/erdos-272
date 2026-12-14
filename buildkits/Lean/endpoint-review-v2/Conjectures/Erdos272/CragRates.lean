module

public import Conjectures.Erdos272.ChannelPrices
public import Conjectures.Erdos272.CragPoint

/-! Identify the numerical price schedule used by the descent with the one
certified by the chain decomposition on each candidate gap. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset ShortBound PairRay
noncomputable section

theorem Crag.rates : Cliff.Rates := by
  intro n t hn ht hu
  refine ⟨⟨Channel.fee n t,?_,?_⟩⟩
  · intro F W D x y hf hb hs hx hy hne hD
    exact Channel.hitPair hf hb hs hx hy hne hD
  have h₁ : Cliff.base368 t = Channel.channelBase t := by interval_cases t <;> rfl
  have h₂ : Cliff.extra368 t = Channel.channelExcess t := by interval_cases t <;> rfl
  rw [h₁,h₂]
  exact Channel.channel368 hn ht hu

end
end Conjectures.Erdos272
