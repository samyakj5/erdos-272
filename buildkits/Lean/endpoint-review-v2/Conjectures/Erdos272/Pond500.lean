module

public import Conjectures.Erdos272.PondSmall
public import Conjectures.Erdos272.PondTableS500k10h10
public import Conjectures.Erdos272.PondTableS500k11h11
public import Conjectures.Erdos272.PondTableS500k12h12
public import Conjectures.Erdos272.PondTableS500k13h13
public import Conjectures.Erdos272.PondTableS538k13h13
public import Conjectures.Erdos272.PondTableS500k14h14
public import Conjectures.Erdos272.PondTableS538k14h14
public import Conjectures.Erdos272.PondTableS500k15h15
public import Conjectures.Erdos272.PondTableS538k15h15
public import Conjectures.Erdos272.PondTableS500k16h16
public import Conjectures.Erdos272.PondTableS538k16h16
public import Conjectures.Erdos272.PondTableS500k17h17
public import Conjectures.Erdos272.PondTableS538k17h17
public import Conjectures.Erdos272.PondTableS500k18h18
public import Conjectures.Erdos272.PondTableS538k18h18
public import Conjectures.Erdos272.PondTableS500k19h19
public import Conjectures.Erdos272.PondTableS538k19h19
public import Conjectures.Erdos272.PondTableS500k20h20
public import Conjectures.Erdos272.PondTableS500k21h22
public import Conjectures.Erdos272.PondTableS500k23h26
public import Conjectures.Erdos272.PondTableS500k27h31
public import Conjectures.Erdos272.PondTableS500k32h37
public import Conjectures.Erdos272.PondTableW500k10h10
public import Conjectures.Erdos272.PondTableW500k11h11
public import Conjectures.Erdos272.PondTableW501k11h11
public import Conjectures.Erdos272.PondTableW502k11h11
public import Conjectures.Erdos272.PondTableW503k11h11
public import Conjectures.Erdos272.PondTableW505k11h11
public import Conjectures.Erdos272.PondTableW510k11h11
public import Conjectures.Erdos272.PondTableW519k11h11
public import Conjectures.Erdos272.PondTableW538k11h11
public import Conjectures.Erdos272.PondTableW500k12h12
public import Conjectures.Erdos272.PondTableW538k12h12
public import Conjectures.Erdos272.PondTableW500k13h13
public import Conjectures.Erdos272.PondTableW510k13h13
public import Conjectures.Erdos272.PondTableW519k13h13
public import Conjectures.Erdos272.PondTableW538k13h13
public import Conjectures.Erdos272.PondTableW500k21h21
public import Conjectures.Erdos272.PondTableW538k21h21
public import Conjectures.Erdos272.PondTableW500k22h23
public import Conjectures.Erdos272.PondTableW500k24h26
public import Conjectures.Erdos272.PondTableW500k27h31
public import Conjectures.Erdos272.PondTableW500k32h37
public import Conjectures.Erdos272.PondTableP500k14h14
public import Conjectures.Erdos272.PondTableP519k14h14
public import Conjectures.Erdos272.PondTableP538k14h14
public import Conjectures.Erdos272.PondTableP500k15h15
public import Conjectures.Erdos272.PondTableP538k15h15
public import Conjectures.Erdos272.PondTableP500k16h16
public import Conjectures.Erdos272.PondTableP519k16h16
public import Conjectures.Erdos272.PondTableP538k16h16
public import Conjectures.Erdos272.PondTableP500k17h17
public import Conjectures.Erdos272.PondTableP519k17h17
public import Conjectures.Erdos272.PondTableP538k17h17
public import Conjectures.Erdos272.PondTableP500k18h18
public import Conjectures.Erdos272.PondTableP538k18h18
public import Conjectures.Erdos272.PondTableP500k19h19
public import Conjectures.Erdos272.PondTableP538k19h19
public import Conjectures.Erdos272.PondTableP500k20h20
public import Conjectures.Erdos272.PondTableP538k20h20
public import Conjectures.Erdos272.PondTableL500k14h14
public import Conjectures.Erdos272.PondTableL519k14h14
public import Conjectures.Erdos272.PondTableL538k14h14
public import Conjectures.Erdos272.PondTableL500k15h15
public import Conjectures.Erdos272.PondTableL519k15h15
public import Conjectures.Erdos272.PondTableL538k15h15
public import Conjectures.Erdos272.PondTableL500k16h16
public import Conjectures.Erdos272.PondTableL519k16h16
public import Conjectures.Erdos272.PondTableL538k16h16
public import Conjectures.Erdos272.PondTableL500k17h17
public import Conjectures.Erdos272.PondTableL519k17h17
public import Conjectures.Erdos272.PondTableL538k17h17
public import Conjectures.Erdos272.PondTableL500k18h18
public import Conjectures.Erdos272.PondTableL519k18h18
public import Conjectures.Erdos272.PondTableL538k18h18
public import Conjectures.Erdos272.PondTableL500k19h19
public import Conjectures.Erdos272.PondTableL538k19h19
public import Conjectures.Erdos272.PondTableL500k20h20
public import Conjectures.Erdos272.PondTableL538k20h20

/-! The tight two-witness estimate for 500 to 574. -/

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 36000
set_option maxHeartbeats 1800000

namespace ShortBound.PondCheck
theorem lower500 : Section false 500 574 10 13 :=
  (joinK (d:=11) (joinK (d:=10) rangeW500k10h10 (joinN (d:=504) (joinN (d:=501) (joinN (d:=500) rangeW500k11h11 rangeW501k11h11) (joinN (d:=502) rangeW502k11h11 rangeW503k11h11)) (joinN (d:=518) (joinN (d:=509) rangeW505k11h11 rangeW510k11h11) (joinN (d:=537) rangeW519k11h11 rangeW538k11h11)))) (joinK (d:=12) (joinN (d:=537) rangeW500k12h12 rangeW538k12h12) (joinN (d:=518) (joinN (d:=509) rangeW500k13h13 rangeW510k13h13) (joinN (d:=537) rangeW519k13h13 rangeW538k13h13))))
theorem upper500 : Section false 500 574 21 37 :=
  (joinK (d:=23) (joinK (d:=21) (joinN (d:=537) rangeW500k21h21 rangeW538k21h21) rangeW500k22h23) (joinK (d:=26) rangeW500k24h26 (joinK (d:=31) rangeW500k27h31 rangeW500k32h37)))
theorem sparse500 : Section true 500 574 10 37 :=
  (joinK (d:=16) (joinK (d:=13) (joinK (d:=11) (joinK (d:=10) rangeS500k10h10 rangeS500k11h11) (joinK (d:=12) rangeS500k12h12 (joinN (d:=537) rangeS500k13h13 rangeS538k13h13))) (joinK (d:=14) (joinN (d:=537) rangeS500k14h14 rangeS538k14h14) (joinK (d:=15) (joinN (d:=537) rangeS500k15h15 rangeS538k15h15) (joinN (d:=537) rangeS500k16h16 rangeS538k16h16)))) (joinK (d:=19) (joinK (d:=17) (joinN (d:=537) rangeS500k17h17 rangeS538k17h17) (joinK (d:=18) (joinN (d:=537) rangeS500k18h18 rangeS538k18h18) (joinN (d:=537) rangeS500k19h19 rangeS538k19h19))) (joinK (d:=22) (joinK (d:=20) rangeS500k20h20 rangeS500k21h22) (joinK (d:=26) rangeS500k23h26 (joinK (d:=31) rangeS500k27h31 rangeS500k32h37)))))
end ShortBound.PondCheck
namespace ShortBound.PondForceCheck
theorem force500 : Section false 500 574 14 20 :=
  (joinK (d:=16) (joinK (d:=14) (joinN (d:=518) rangeP500k14h14 (joinN (d:=537) rangeP519k14h14 rangeP538k14h14)) (joinK (d:=15) (joinN (d:=537) rangeP500k15h15 rangeP538k15h15) (joinN (d:=518) rangeP500k16h16 (joinN (d:=537) rangeP519k16h16 rangeP538k16h16)))) (joinK (d:=18) (joinK (d:=17) (joinN (d:=518) rangeP500k17h17 (joinN (d:=537) rangeP519k17h17 rangeP538k17h17)) (joinN (d:=537) rangeP500k18h18 rangeP538k18h18)) (joinK (d:=19) (joinN (d:=537) rangeP500k19h19 rangeP538k19h19) (joinN (d:=537) rangeP500k20h20 rangeP538k20h20))))
end ShortBound.PondForceCheck
namespace ShortBound.PondLiteCheck
theorem lite500 : Section 500 574 14 20 :=
  (joinK (d:=16) (joinK (d:=14) (joinN (d:=518) rangeL500k14h14 (joinN (d:=537) rangeL519k14h14 rangeL538k14h14)) (joinK (d:=15) (joinN (d:=518) rangeL500k15h15 (joinN (d:=537) rangeL519k15h15 rangeL538k15h15)) (joinN (d:=518) rangeL500k16h16 (joinN (d:=537) rangeL519k16h16 rangeL538k16h16)))) (joinK (d:=18) (joinK (d:=17) (joinN (d:=518) rangeL500k17h17 (joinN (d:=537) rangeL519k17h17 rangeL538k17h17)) (joinN (d:=518) rangeL500k18h18 (joinN (d:=537) rangeL519k18h18 rangeL538k18h18))) (joinK (d:=19) (joinN (d:=537) rangeL500k19h19 rangeL538k19h19) (joinN (d:=537) rangeL500k20h20 rangeL538k20h20))))
end ShortBound.PondLiteCheck

theorem WorstPoint.Second.pond500 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 500 ≤ n) (hM : n ≤ 574) (hk : Y.card ≤ B.card) (hl : Y.card ≤ 9 → B.card ≤ 2*Y.card)
    (hs : B.card ≤ 37) (hY : 2 ≤ Y.card) : F.card ≤ szabo n := by
  by_cases he : Y.card ≤ 9
  · exact r.pond_small h hn hM hk (hl he) hY he
  rcases Gram.split h r (by omega) (by omega) with ha|ha
  · by_cases hh : Y.card ≤ 13
    · exact ShortBound.PondCheck.lower500 h r ha hk hs hn hM (by omega) hh
    by_cases hh' : 21 ≤ Y.card
    · exact ShortBound.PondCheck.upper500 h r ha hk hs hn hM hh' (by omega)
    by_cases hd : (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card
    · exact ShortBound.PondLiteCheck.lite500 h r ha hd hk hs hn hM (by omega) (by omega)
    have hb := WorstPoint.Dawn.dense h r hk (by omega) (lt_of_not_ge hd)
    exact ShortBound.PondForceCheck.force500 h r ha hb hk hs hn hM (by omega) (by omega)
  exact ShortBound.PondCheck.sparse500 h r ha hk hs hn hM (by omega) (by omega)

end Conjectures.Erdos272
