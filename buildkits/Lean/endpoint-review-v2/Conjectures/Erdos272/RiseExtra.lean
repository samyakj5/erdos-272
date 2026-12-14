module

public import Conjectures.Erdos272.RiseExtraTableextraS632k12h13
public import Conjectures.Erdos272.RiseExtraTableextraS632k14h14
public import Conjectures.Erdos272.RiseExtraTableextraS632k15h15
public import Conjectures.Erdos272.RiseExtraTableextraS632k16h16
public import Conjectures.Erdos272.RiseExtraTableextraS661k16h16
public import Conjectures.Erdos272.RiseExtraTableextraS632k17h17
public import Conjectures.Erdos272.RiseExtraTableextraS661k17h17
public import Conjectures.Erdos272.RiseExtraTableextraW632k12h12
public import Conjectures.Erdos272.RiseExtraTableextraW632k13h13
public import Conjectures.Erdos272.RiseExtraTableextraW632k14h14
public import Conjectures.Erdos272.RiseExtraTableextraW632k15h15
public import Conjectures.Erdos272.RiseExtraTableextraW647k15h15
public import Conjectures.Erdos272.RiseExtraTableextraW661k15h15
public import Conjectures.Erdos272.RiseExtraTableextraP632k16h16
public import Conjectures.Erdos272.RiseExtraTableextraP661k16h16
public import Conjectures.Erdos272.RiseExtraTableextraP632k17h17
public import Conjectures.Erdos272.RiseExtraTableextraP640k17h17
public import Conjectures.Erdos272.RiseExtraTableextraP647k17h17
public import Conjectures.Erdos272.RiseExtraTableextraP661k17h17
public import Conjectures.Erdos272.RiseExtraTableextraL632k16h16
public import Conjectures.Erdos272.RiseExtraTableextraL640k16h16
public import Conjectures.Erdos272.RiseExtraTableextraL647k16h16
public import Conjectures.Erdos272.RiseExtraTableextraL661k16h16
public import Conjectures.Erdos272.RiseExtraTableextraL632k17h17
public import Conjectures.Erdos272.RiseExtraTableextraL634k17h17
public import Conjectures.Erdos272.RiseExtraTableextraL636k17h17
public import Conjectures.Erdos272.RiseExtraTableextraL640k17h17
public import Conjectures.Erdos272.RiseExtraTableextraL647k17h17
public import Conjectures.Erdos272.RiseExtraTableextraL661k17h17

/-! The tight two-witness estimate for 632 to 689. -/

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 36000
set_option maxHeartbeats 1800000

namespace ShortBound.RiseExtraCheck
theorem lower632 : Section false 632 689 12 15 :=
  (joinK (d:=14) (joinK (d:=12) rangeextraW632k12h12 (joinK (d:=13) rangeextraW632k13h13 rangeextraW632k14h14)) (joinN (d:=646) rangeextraW632k15h15 (joinN (d:=660) rangeextraW647k15h15 rangeextraW661k15h15)))
theorem sparse632 : Section true 632 689 12 17 :=
  (joinK (d:=15) (joinK (d:=13) rangeextraS632k12h13 (joinK (d:=14) rangeextraS632k14h14 rangeextraS632k15h15)) (joinK (d:=16) (joinN (d:=660) rangeextraS632k16h16 rangeextraS661k16h16) (joinN (d:=660) rangeextraS632k17h17 rangeextraS661k17h17)))
end ShortBound.RiseExtraCheck
namespace ShortBound.RiseExtraForceCheck
theorem force632 : Section false 632 689 16 17 :=
  (joinK (d:=16) (joinN (d:=660) rangeextraP632k16h16 rangeextraP661k16h16) (joinN (d:=646) (joinN (d:=639) rangeextraP632k17h17 rangeextraP640k17h17) (joinN (d:=660) rangeextraP647k17h17 rangeextraP661k17h17)))
end ShortBound.RiseExtraForceCheck
namespace ShortBound.RiseExtraLiteCheck
theorem lite632 : Section 632 689 16 17 :=
  (joinK (d:=16) (joinN (d:=646) (joinN (d:=639) rangeextraL632k16h16 rangeextraL640k16h16) (joinN (d:=660) rangeextraL647k16h16 rangeextraL661k16h16)) (joinN (d:=639) (joinN (d:=633) rangeextraL632k17h17 (joinN (d:=635) rangeextraL634k17h17 rangeextraL636k17h17)) (joinN (d:=646) rangeextraL640k17h17 (joinN (d:=660) rangeextraL647k17h17 rangeextraL661k17h17))))
end ShortBound.RiseExtraLiteCheck

theorem WorstPoint.Second.rise_extra {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 632 ≤ n) (hM : n ≤ 689) (hk : Y.card ≤ B.card) (hl : B.card*4 ≤ Y.card*7)
    (hs : 10000*B.card ≤ 640*n) (hY : 12 ≤ Y.card) (hY' : Y.card ≤ 17) : F.card ≤ szabo n := by
  have hs : 50*B.card ≤ 3*n := by omega
  rcases Gram.split h r (by omega) (by omega) with ha|ha
  · by_cases hh : Y.card ≤ 15
    · exact ShortBound.RiseExtraCheck.lower632 h r ha hk hl hs hn hM (by omega) hh
    by_cases hd : (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card
    · exact ShortBound.RiseExtraLiteCheck.lite632 h r ha hd hk hl hs hn hM (by omega) (by omega)
    have hb := WorstPoint.Dawn.dense h r hk (by omega) (lt_of_not_ge hd)
    exact ShortBound.RiseExtraForceCheck.force632 h r ha hb hk hl hs hn hM (by omega) (by omega)
  exact ShortBound.RiseExtraCheck.sparse632 h r ha hk hl hs hn hM (by omega) (by omega)

end Conjectures.Erdos272
