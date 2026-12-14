module

public import Conjectures.Erdos272.BarCases
public import Conjectures.Erdos272.LagoonSmall
public import Conjectures.Erdos272.LagoonTableW6d0n300k6h6
public import Conjectures.Erdos272.LagoonTableS6d0n300k6h6
public import Conjectures.Erdos272.LagoonTableW7d0n300k7h7
public import Conjectures.Erdos272.LagoonTableW7d0n335k7h7
public import Conjectures.Erdos272.LagoonTableS7d0n300k7h7
public import Conjectures.Erdos272.LagoonTableL0d0n300k8h8
public import Conjectures.Erdos272.LagoonTableL0d0n318k8h8
public import Conjectures.Erdos272.LagoonTableL0d0n335k8h8
public import Conjectures.Erdos272.LagoonTableP0d0n300k8h8
public import Conjectures.Erdos272.LagoonTableP0d0n335k8h8
public import Conjectures.Erdos272.LagoonTableS0d0n300k8h8

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace ShortBound.LagoonCheck
theorem lagoonJoinW6r6d0 : Section false 6 0 300 368 6 6 :=
  rangeW6d0n300k6h6
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinS6r6d0 : Section true 6 0 300 368 6 6 :=
  rangeS6d0n300k6h6
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinW7r7d0 : Section false 7 0 300 368 7 7 :=
  (joinN (d:=334) rangeW7d0n300k7h7 rangeW7d0n335k7h7)
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinS7r7d0 : Section true 7 0 300 368 7 7 :=
  rangeS7d0n300k7h7
end ShortBound.LagoonCheck

namespace ShortBound.LagoonLiteCheck
theorem lagoonJoinL8r0d0 : Section 0 0 300 368 8 8 :=
  (joinN (d:=317) rangeL0d0n300k8h8 (joinN (d:=334) rangeL0d0n318k8h8 rangeL0d0n335k8h8))
end ShortBound.LagoonLiteCheck

namespace ShortBound.LagoonForceCheck
theorem lagoonJoinP8r0d0 : Section false 0 0 300 368 8 8 :=
  (joinN (d:=334) rangeP0d0n300k8h8 rangeP0d0n335k8h8)
end ShortBound.LagoonForceCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinS8r0d0 : Section true 0 0 300 368 8 8 :=
  rangeS0d0n300k8h8
end ShortBound.LagoonCheck

theorem WorstPoint.Second.lagoonEight {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 300 ≤ n) (hM : n ≤ 368) (hk : Y.card ≤ B.card)
    (hl : B.card ≤ 2*Y.card) (hy : Y.card ≤ 8) (hh : 8 ≤ Y.card → B.card ≤ 8) :
    F.card ≤ szabo n := by
  by_cases he : Y.card ≤ 5
  · exact r.lagoon_small h (by omega) hM hk hl he (by omega)
  rcases ShortBound.Bar.divide h r (by omega) (by omega) with ⟨ha,hh₀⟩|ha
  · by_cases h6 : Y.card ≤ 6
    · exact ShortBound.LagoonCheck.lagoonJoinW6r6d0 h r ha (fun _ => hh₀) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases h7 : Y.card ≤ 7
    · exact ShortBound.LagoonCheck.lagoonJoinW7r7d0 h r ha (fun _ => hh₀) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases hd : (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card
    · exact ShortBound.LagoonLiteCheck.lagoonJoinL8r0d0 h r ha (fun _ => hh₀) hd hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    have hs := lt_of_not_ge hd
    exact ShortBound.LagoonForceCheck.lagoonJoinP8r0d0 h r ha (fun _ => ShortBound.Bar.dense h (by omega) hs)
      (WorstPoint.Dawn.dense h r hk (by omega) hs) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases h6 : Y.card ≤ 6
  · exact ShortBound.LagoonCheck.lagoonJoinS6r6d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases h7 : Y.card ≤ 7
  · exact ShortBound.LagoonCheck.lagoonJoinS7r7d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  exact ShortBound.LagoonCheck.lagoonJoinS8r0d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)

end Conjectures.Erdos272
