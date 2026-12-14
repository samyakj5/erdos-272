module

public import Conjectures.Erdos272.BarCases
public import Conjectures.Erdos272.LagoonTableW25d0n300k18h18
public import Conjectures.Erdos272.LagoonTableW25d0n318k18h18
public import Conjectures.Erdos272.LagoonTableW25d0n335k18h18
public import Conjectures.Erdos272.LagoonTableW25d0n344k18h18
public import Conjectures.Erdos272.LagoonTableW25d0n352k18h18
public import Conjectures.Erdos272.LagoonTableW25d0n361k18h18
public import Conjectures.Erdos272.LagoonTableW24d0n300k19h19
public import Conjectures.Erdos272.LagoonTableW24d0n335k19h19
public import Conjectures.Erdos272.LagoonTableW23d0n300k20h21
public import Conjectures.Erdos272.LagoonTableW21d0n300k22h25
public import Conjectures.Erdos272.LagoonTableW17d0n300k26h31
public import Conjectures.Erdos272.LagoonTableW11d0n300k32h43
public import Conjectures.Erdos272.LagoonTableS25d0n300k18h18
public import Conjectures.Erdos272.LagoonTableS25d0n335k18h18
public import Conjectures.Erdos272.LagoonTableS24d0n300k19h19
public import Conjectures.Erdos272.LagoonTableS23d0n300k20h21
public import Conjectures.Erdos272.LagoonTableS21d0n300k22h25
public import Conjectures.Erdos272.LagoonTableS17d0n300k26h31
public import Conjectures.Erdos272.LagoonTableS11d0n300k32h43

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace ShortBound.LagoonCheck
theorem lagoonJoinW18r25d0 : Section false 25 0 300 368 18 18 :=
  (joinN (d:=343) (joinN (d:=317) rangeW25d0n300k18h18 (joinN (d:=334) rangeW25d0n318k18h18 rangeW25d0n335k18h18)) (joinN (d:=351) rangeW25d0n344k18h18 (joinN (d:=360) rangeW25d0n352k18h18 rangeW25d0n361k18h18)))
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinW19r24d0 : Section false 24 0 300 368 19 19 :=
  (joinN (d:=334) rangeW24d0n300k19h19 rangeW24d0n335k19h19)
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinW20r23d0 : Section false 23 0 300 368 20 21 :=
  rangeW23d0n300k20h21
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinW22r21d0 : Section false 21 0 300 368 22 25 :=
  rangeW21d0n300k22h25
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinW26r17d0 : Section false 17 0 300 368 26 31 :=
  rangeW17d0n300k26h31
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinW32r11d0 : Section false 11 0 300 368 32 43 :=
  rangeW11d0n300k32h43
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinS18r25d0 : Section true 25 0 300 368 18 18 :=
  (joinN (d:=334) rangeS25d0n300k18h18 rangeS25d0n335k18h18)
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinS19r24d0 : Section true 24 0 300 368 19 19 :=
  rangeS24d0n300k19h19
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinS20r23d0 : Section true 23 0 300 368 20 21 :=
  rangeS23d0n300k20h21
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinS22r21d0 : Section true 21 0 300 368 22 25 :=
  rangeS21d0n300k22h25
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinS26r17d0 : Section true 17 0 300 368 26 31 :=
  rangeS17d0n300k26h31
end ShortBound.LagoonCheck

namespace ShortBound.LagoonCheck
theorem lagoonJoinS32r11d0 : Section true 11 0 300 368 32 43 :=
  rangeS11d0n300k32h43
end ShortBound.LagoonCheck

theorem WorstPoint.Second.lagoonEighteen {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 300 ≤ n) (hM : n ≤ 368) (hk : Y.card ≤ B.card)
    (hy : 18 ≤ Y.card) (hh : B.card ≤ 43) :
    F.card ≤ szabo n := by
  rcases ShortBound.Bar.divide h r (by omega) (by omega) with ⟨ha,hh₀⟩|ha
  · by_cases hy_18 : Y.card ≤ 18
    · exact ShortBound.LagoonCheck.lagoonJoinW18r25d0 h r ha (fun _ => hh₀) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases hy_19 : Y.card ≤ 19
    · exact ShortBound.LagoonCheck.lagoonJoinW19r24d0 h r ha (fun _ => hh₀) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases hy_20 : Y.card ≤ 21
    · exact ShortBound.LagoonCheck.lagoonJoinW20r23d0 h r ha (fun _ => hh₀) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases hy_22 : Y.card ≤ 25
    · exact ShortBound.LagoonCheck.lagoonJoinW22r21d0 h r ha (fun _ => hh₀) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases hy_26 : Y.card ≤ 31
    · exact ShortBound.LagoonCheck.lagoonJoinW26r17d0 h r ha (fun _ => hh₀) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    exact ShortBound.LagoonCheck.lagoonJoinW32r11d0 h r ha (fun _ => hh₀) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases hy_18 : Y.card ≤ 18
  · exact ShortBound.LagoonCheck.lagoonJoinS18r25d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases hy_19 : Y.card ≤ 19
  · exact ShortBound.LagoonCheck.lagoonJoinS19r24d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases hy_20 : Y.card ≤ 21
  · exact ShortBound.LagoonCheck.lagoonJoinS20r23d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases hy_22 : Y.card ≤ 25
  · exact ShortBound.LagoonCheck.lagoonJoinS22r21d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases hy_26 : Y.card ≤ 31
  · exact ShortBound.LagoonCheck.lagoonJoinS26r17d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  exact ShortBound.LagoonCheck.lagoonJoinS32r11d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)

end Conjectures.Erdos272
