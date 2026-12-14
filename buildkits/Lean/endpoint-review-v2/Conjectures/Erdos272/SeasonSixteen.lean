module

public import Conjectures.Erdos272.BarCases
public import Conjectures.Erdos272.SeasonTableL1d0n300k16h16
public import Conjectures.Erdos272.SeasonTableL1d0n309k16h16
public import Conjectures.Erdos272.SeasonTableL1d0n318k16h16
public import Conjectures.Erdos272.SeasonTableL1d0n327k16h16
public import Conjectures.Erdos272.SeasonTableL1d0n335k16h16
public import Conjectures.Erdos272.SeasonTableL1d0n344k16h16
public import Conjectures.Erdos272.SeasonTableL1d0n352k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n300k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n303k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n305k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n309k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n312k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n314k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n318k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n323k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n327k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n331k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n335k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n340k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n344k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n352k16h16
public import Conjectures.Erdos272.SeasonTableP1d0n361k16h16
public import Conjectures.Erdos272.SeasonTableW27d2n300k16h16
public import Conjectures.Erdos272.SeasonTableW27d2n318k16h16
public import Conjectures.Erdos272.SeasonTableW27d2n335k16h16
public import Conjectures.Erdos272.SeasonTableW27d2n352k16h16
public import Conjectures.Erdos272.SeasonTableW26d0n300k17h17
public import Conjectures.Erdos272.SeasonTableW26d0n318k17h17
public import Conjectures.Erdos272.SeasonTableW26d0n335k17h17
public import Conjectures.Erdos272.SeasonTableW26d0n352k17h17
public import Conjectures.Erdos272.SeasonTableS27d0n300k16h16
public import Conjectures.Erdos272.SeasonTableS27d0n335k16h16
public import Conjectures.Erdos272.SeasonTableS27d0n352k16h16
public import Conjectures.Erdos272.SeasonTableS26d0n300k17h17

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace ShortBound.SeasonLiteCheck
theorem seasonJoinL16r1d0 : Section 1 0 300 368 16 16 :=
  (joinN (d:=326) (joinN (d:=308) rangeL1d0n300k16h16 (joinN (d:=317) rangeL1d0n309k16h16 rangeL1d0n318k16h16)) (joinN (d:=343) (joinN (d:=334) rangeL1d0n327k16h16 rangeL1d0n335k16h16) (joinN (d:=351) rangeL1d0n344k16h16 rangeL1d0n352k16h16)))
end ShortBound.SeasonLiteCheck

namespace ShortBound.SeasonForceCheck
theorem seasonJoinP16r1d0 : Section false 1 0 300 368 16 16 :=
  (joinN (d:=322) (joinN (d:=308) (joinN (d:=302) rangeP1d0n300k16h16 (joinN (d:=304) rangeP1d0n303k16h16 rangeP1d0n305k16h16)) (joinN (d:=313) (joinN (d:=311) rangeP1d0n309k16h16 rangeP1d0n312k16h16) (joinN (d:=317) rangeP1d0n314k16h16 rangeP1d0n318k16h16))) (joinN (d:=339) (joinN (d:=330) (joinN (d:=326) rangeP1d0n323k16h16 rangeP1d0n327k16h16) (joinN (d:=334) rangeP1d0n331k16h16 rangeP1d0n335k16h16)) (joinN (d:=351) (joinN (d:=343) rangeP1d0n340k16h16 rangeP1d0n344k16h16) (joinN (d:=360) rangeP1d0n352k16h16 rangeP1d0n361k16h16))))
end ShortBound.SeasonForceCheck

namespace ShortBound.SeasonCheck
theorem seasonJoinW16r27d2 : Section false 27 2 300 368 16 16 :=
  (joinN (d:=334) (joinN (d:=317) rangeW27d2n300k16h16 rangeW27d2n318k16h16) (joinN (d:=351) rangeW27d2n335k16h16 rangeW27d2n352k16h16))
end ShortBound.SeasonCheck

namespace ShortBound.SeasonCheck
theorem seasonJoinW17r26d0 : Section false 26 0 300 368 17 17 :=
  (joinN (d:=334) (joinN (d:=317) rangeW26d0n300k17h17 rangeW26d0n318k17h17) (joinN (d:=351) rangeW26d0n335k17h17 rangeW26d0n352k17h17))
end ShortBound.SeasonCheck

namespace ShortBound.SeasonCheck
theorem seasonJoinS16r27d0 : Section true 27 0 300 368 16 16 :=
  (joinN (d:=334) rangeS27d0n300k16h16 (joinN (d:=351) rangeS27d0n335k16h16 rangeS27d0n352k16h16))
end ShortBound.SeasonCheck

namespace ShortBound.SeasonCheck
theorem seasonJoinS17r26d0 : Section true 26 0 300 368 17 17 :=
  rangeS26d0n300k17h17
end ShortBound.SeasonCheck

theorem WorstPoint.Second.seasonSixteen {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 300 ≤ n) (hM : n ≤ 368) (hk : Y.card ≤ B.card)
    (hy : 16 ≤ Y.card) (hu : Y.card ≤ 17) (hh : B.card ≤ 43) :
    F.card ≤ szabo n := by
  rcases ShortBound.Bar.divide h r (by omega) (by omega) with ⟨ha,hh₀⟩|ha
  · by_cases h17 : 17 ≤ Y.card
    · exact ShortBound.SeasonCheck.seasonJoinW17r26d0 h r ha (fun _ => hh₀) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    by_cases hh' : 18 ≤ B.card
    · exact ShortBound.SeasonCheck.seasonJoinW16r27d2 h r ha (fun _ => hh₀) hk (by omega) (by omega) (.inr (by change Y.card + 2 ≤ B.card; omega)) hn hM (by omega) (by omega)
    by_cases hd : (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card
    · exact ShortBound.SeasonLiteCheck.seasonJoinL16r1d0 h r ha (fun _ => hh₀) hd hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
    have hs := lt_of_not_ge hd
    exact ShortBound.SeasonForceCheck.seasonJoinP16r1d0 h r ha (fun _ => ShortBound.Bar.dense h (by omega) hs)
      (WorstPoint.Dawn.dense h r hk (by omega) hs) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  by_cases h16 : Y.card ≤ 16
  · exact ShortBound.SeasonCheck.seasonJoinS16r27d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)
  exact ShortBound.SeasonCheck.seasonJoinS17r26d0 h r ha (by intro he; contradiction) hk (by omega) (by omega) (.inl rfl) hn hM (by omega) (by omega)

end Conjectures.Erdos272
