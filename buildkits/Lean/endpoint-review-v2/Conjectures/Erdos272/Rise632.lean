module

public import Conjectures.Erdos272.DawnSmall
public import Conjectures.Erdos272.RiseBridge
public import Conjectures.Erdos272.RiseTableS632k8h9
public import Conjectures.Erdos272.RiseTableS632k10h11
public import Conjectures.Erdos272.RiseTableS632k12h13
public import Conjectures.Erdos272.RiseTableS632k14h14
public import Conjectures.Erdos272.RiseTableS632k15h15
public import Conjectures.Erdos272.RiseTableS632k16h16
public import Conjectures.Erdos272.RiseTableS661k16h16
public import Conjectures.Erdos272.RiseTableS632k17h17
public import Conjectures.Erdos272.RiseTableS661k17h17
public import Conjectures.Erdos272.RiseTableS632k18h18
public import Conjectures.Erdos272.RiseTableS661k18h18
public import Conjectures.Erdos272.RiseTableS632k19h19
public import Conjectures.Erdos272.RiseTableS661k19h19
public import Conjectures.Erdos272.RiseTableS632k20h20
public import Conjectures.Erdos272.RiseTableS632k21h21
public import Conjectures.Erdos272.RiseTableS632k22h22
public import Conjectures.Erdos272.RiseTableS632k23h26
public import Conjectures.Erdos272.RiseTableS632k27h31
public import Conjectures.Erdos272.RiseTableS632k32h44
public import Conjectures.Erdos272.RiseTableW632k8h9
public import Conjectures.Erdos272.RiseTableW632k10h11
public import Conjectures.Erdos272.RiseTableW632k12h13
public import Conjectures.Erdos272.RiseTableW632k14h14
public import Conjectures.Erdos272.RiseTableW632k15h15
public import Conjectures.Erdos272.RiseTableW661k15h15
public import Conjectures.Erdos272.RiseTableW632k21h21
public import Conjectures.Erdos272.RiseTableW661k21h21
public import Conjectures.Erdos272.RiseTableW632k22h22
public import Conjectures.Erdos272.RiseTableW647k22h22
public import Conjectures.Erdos272.RiseTableW661k22h22
public import Conjectures.Erdos272.RiseTableW632k23h23
public import Conjectures.Erdos272.RiseTableW632k24h26
public import Conjectures.Erdos272.RiseTableW632k27h31
public import Conjectures.Erdos272.RiseTableW632k32h44
public import Conjectures.Erdos272.RiseTableP632k16h16
public import Conjectures.Erdos272.RiseTableP661k16h16
public import Conjectures.Erdos272.RiseTableP632k17h17
public import Conjectures.Erdos272.RiseTableP647k17h17
public import Conjectures.Erdos272.RiseTableP661k17h17
public import Conjectures.Erdos272.RiseTableP632k18h18
public import Conjectures.Erdos272.RiseTableP647k18h18
public import Conjectures.Erdos272.RiseTableP661k18h18
public import Conjectures.Erdos272.RiseTableP632k19h19
public import Conjectures.Erdos272.RiseTableP647k19h19
public import Conjectures.Erdos272.RiseTableP661k19h19
public import Conjectures.Erdos272.RiseTableP632k20h20
public import Conjectures.Erdos272.RiseTableP661k20h20
public import Conjectures.Erdos272.RiseTableL632k16h16
public import Conjectures.Erdos272.RiseTableL647k16h16
public import Conjectures.Erdos272.RiseTableL661k16h16
public import Conjectures.Erdos272.RiseTableL632k17h17
public import Conjectures.Erdos272.RiseTableL636k17h17
public import Conjectures.Erdos272.RiseTableL640k17h17
public import Conjectures.Erdos272.RiseTableL647k17h17
public import Conjectures.Erdos272.RiseTableL661k17h17
public import Conjectures.Erdos272.RiseTableL632k18h18
public import Conjectures.Erdos272.RiseTableL640k18h18
public import Conjectures.Erdos272.RiseTableL647k18h18
public import Conjectures.Erdos272.RiseTableL661k18h18
public import Conjectures.Erdos272.RiseTableL632k19h19
public import Conjectures.Erdos272.RiseTableL647k19h19
public import Conjectures.Erdos272.RiseTableL661k19h19
public import Conjectures.Erdos272.RiseTableL632k20h20
public import Conjectures.Erdos272.RiseTableL661k20h20

/-! The tight two-witness estimate for 632 to 689. -/

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 36000
set_option maxHeartbeats 1800000

namespace ShortBound.RiseCheck
theorem lower632 : Section false 632 689 8 15 :=
  (joinK (d:=13) (joinK (d:=9) rangeW632k8h9 (joinK (d:=11) rangeW632k10h11 rangeW632k12h13)) (joinK (d:=14) rangeW632k14h14 (joinN (d:=660) rangeW632k15h15 rangeW661k15h15)))
theorem upper632 : Section false 632 689 21 44 :=
  (joinK (d:=22) (joinK (d:=21) (joinN (d:=660) rangeW632k21h21 rangeW661k21h21) (joinN (d:=646) rangeW632k22h22 (joinN (d:=660) rangeW647k22h22 rangeW661k22h22))) (joinK (d:=26) (joinK (d:=23) rangeW632k23h23 rangeW632k24h26) (joinK (d:=31) rangeW632k27h31 rangeW632k32h44)))
theorem sparse632 : Section true 632 689 8 44 :=
  (joinK (d:=17) (joinK (d:=14) (joinK (d:=11) (joinK (d:=9) rangeS632k8h9 rangeS632k10h11) (joinK (d:=13) rangeS632k12h13 rangeS632k14h14)) (joinK (d:=16) (joinK (d:=15) rangeS632k15h15 (joinN (d:=660) rangeS632k16h16 rangeS661k16h16)) (joinN (d:=660) rangeS632k17h17 rangeS661k17h17))) (joinK (d:=20) (joinK (d:=18) (joinN (d:=660) rangeS632k18h18 rangeS661k18h18) (joinK (d:=19) (joinN (d:=660) rangeS632k19h19 rangeS661k19h19) rangeS632k20h20)) (joinK (d:=22) (joinK (d:=21) rangeS632k21h21 rangeS632k22h22) (joinK (d:=26) rangeS632k23h26 (joinK (d:=31) rangeS632k27h31 rangeS632k32h44)))))
end ShortBound.RiseCheck
namespace ShortBound.RiseForceCheck
theorem force632 : Section false 632 689 16 20 :=
  (joinK (d:=17) (joinK (d:=16) (joinN (d:=660) rangeP632k16h16 rangeP661k16h16) (joinN (d:=646) rangeP632k17h17 (joinN (d:=660) rangeP647k17h17 rangeP661k17h17))) (joinK (d:=18) (joinN (d:=646) rangeP632k18h18 (joinN (d:=660) rangeP647k18h18 rangeP661k18h18)) (joinK (d:=19) (joinN (d:=646) rangeP632k19h19 (joinN (d:=660) rangeP647k19h19 rangeP661k19h19)) (joinN (d:=660) rangeP632k20h20 rangeP661k20h20))))
end ShortBound.RiseForceCheck
namespace ShortBound.RiseLiteCheck
theorem lite632 : Section 632 689 16 20 :=
  (joinK (d:=17) (joinK (d:=16) (joinN (d:=646) rangeL632k16h16 (joinN (d:=660) rangeL647k16h16 rangeL661k16h16)) (joinN (d:=639) (joinN (d:=635) rangeL632k17h17 rangeL636k17h17) (joinN (d:=646) rangeL640k17h17 (joinN (d:=660) rangeL647k17h17 rangeL661k17h17)))) (joinK (d:=18) (joinN (d:=646) (joinN (d:=639) rangeL632k18h18 rangeL640k18h18) (joinN (d:=660) rangeL647k18h18 rangeL661k18h18)) (joinK (d:=19) (joinN (d:=646) rangeL632k19h19 (joinN (d:=660) rangeL647k19h19 rangeL661k19h19)) (joinN (d:=660) rangeL632k20h20 rangeL661k20h20))))
end ShortBound.RiseLiteCheck

theorem WorstPoint.Second.rise632 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 632 ≤ n) (hM : n ≤ 689) (hk : Y.card ≤ B.card) (hl : B.card*5 ≤ Y.card*8)
    (hs : 10000*B.card ≤ 640*n) (hY : 2 ≤ Y.card) : F.card ≤ szabo n := by
  by_cases ht : 50*B.card ≤ 3*n
  case neg => exact r.rise_bridge h hn hM hk hl hs (lt_of_not_ge ht)
  have hs := ht
  by_cases he : Y.card ≤ 7
  · exact r.dawn_small h (by omega) (by omega) hk hl hs hY he
  rcases Gram.split h r (by omega) (by omega) with ha|ha
  · by_cases hh : Y.card ≤ 15
    · exact ShortBound.RiseCheck.lower632 h r ha hk hl hs hn hM (by omega) hh
    by_cases hh' : 21 ≤ Y.card
    · exact ShortBound.RiseCheck.upper632 h r ha hk hl hs hn hM hh' (by omega)
    by_cases hd : (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card
    · exact ShortBound.RiseLiteCheck.lite632 h r ha hd hk hl hs hn hM (by omega) (by omega)
    have hb := WorstPoint.Dawn.dense h r hk (by omega) (lt_of_not_ge hd)
    exact ShortBound.RiseForceCheck.force632 h r ha hb hk hl hs hn hM (by omega) (by omega)
  exact ShortBound.RiseCheck.sparse632 h r ha hk hl hs hn hM (by omega) (by omega)

end Conjectures.Erdos272

