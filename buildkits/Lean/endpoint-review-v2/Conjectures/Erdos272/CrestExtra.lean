module

public import Conjectures.Erdos272.SpurExtraTableextraS575k10h11
public import Conjectures.Erdos272.SpurExtraTableextraS575k12h12
public import Conjectures.Erdos272.SpurExtraTableextraS575k13h13
public import Conjectures.Erdos272.SpurExtraTableextraS575k14h14
public import Conjectures.Erdos272.SpurExtraTableextraS575k15h15
public import Conjectures.Erdos272.SpurExtraTableextraS604k15h15
public import Conjectures.Erdos272.SpurExtraTableextraS575k16h16
public import Conjectures.Erdos272.SpurExtraTableextraS604k16h16
public import Conjectures.Erdos272.SpurExtraTableextraS575k17h17
public import Conjectures.Erdos272.SpurExtraTableextraS604k17h17
public import Conjectures.Erdos272.SpurExtraTableextraS575k18h18
public import Conjectures.Erdos272.SpurExtraTableextraS604k18h18
public import Conjectures.Erdos272.SpurExtraTableextraW575k10h11
public import Conjectures.Erdos272.SpurExtraTableextraW575k12h12
public import Conjectures.Erdos272.SpurExtraTableextraW575k13h13
public import Conjectures.Erdos272.SpurExtraTableextraP575k14h14
public import Conjectures.Erdos272.SpurExtraTableextraP575k15h15
public import Conjectures.Erdos272.SpurExtraTableextraP604k15h15
public import Conjectures.Erdos272.SpurExtraTableextraP575k16h16
public import Conjectures.Erdos272.SpurExtraTableextraP590k16h16
public import Conjectures.Erdos272.SpurExtraTableextraP604k16h16
public import Conjectures.Erdos272.SpurExtraTableextraP575k17h17
public import Conjectures.Erdos272.SpurExtraTableextraP583k17h17
public import Conjectures.Erdos272.SpurExtraTableextraP590k17h17
public import Conjectures.Erdos272.SpurExtraTableextraP604k17h17
public import Conjectures.Erdos272.SpurExtraTableextraP575k18h18
public import Conjectures.Erdos272.SpurExtraTableextraP583k18h18
public import Conjectures.Erdos272.SpurExtraTableextraP590k18h18
public import Conjectures.Erdos272.SpurExtraTableextraP604k18h18
public import Conjectures.Erdos272.SpurExtraTableextraL575k14h14
public import Conjectures.Erdos272.SpurExtraTableextraL604k14h14
public import Conjectures.Erdos272.SpurExtraTableextraL575k15h15
public import Conjectures.Erdos272.SpurExtraTableextraL590k15h15
public import Conjectures.Erdos272.SpurExtraTableextraL604k15h15
public import Conjectures.Erdos272.SpurExtraTableextraL575k16h16
public import Conjectures.Erdos272.SpurExtraTableextraL583k16h16
public import Conjectures.Erdos272.SpurExtraTableextraL590k16h16
public import Conjectures.Erdos272.SpurExtraTableextraL604k16h16
public import Conjectures.Erdos272.SpurExtraTableextraL575k17h17
public import Conjectures.Erdos272.SpurExtraTableextraL579k17h17
public import Conjectures.Erdos272.SpurExtraTableextraL583k17h17
public import Conjectures.Erdos272.SpurExtraTableextraL590k17h17
public import Conjectures.Erdos272.SpurExtraTableextraL604k17h17
public import Conjectures.Erdos272.SpurExtraTableextraL575k18h18
public import Conjectures.Erdos272.SpurExtraTableextraL590k18h18
public import Conjectures.Erdos272.SpurExtraTableextraL604k18h18

/-! The tight two-witness estimate for 575 to 631. -/

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 36000
set_option maxHeartbeats 1800000

namespace ShortBound.SpurExtraCheck
theorem lower575 : Section false 575 631 10 13 :=
  (joinK (d:=11) rangeextraW575k10h11 (joinK (d:=12) rangeextraW575k12h12 rangeextraW575k13h13))
theorem sparse575 : Section true 575 631 10 18 :=
  (joinK (d:=15) (joinK (d:=13) (joinK (d:=11) rangeextraS575k10h11 (joinK (d:=12) rangeextraS575k12h12 rangeextraS575k13h13)) (joinK (d:=14) rangeextraS575k14h14 (joinN (d:=603) rangeextraS575k15h15 rangeextraS604k15h15))) (joinK (d:=16) (joinN (d:=603) rangeextraS575k16h16 rangeextraS604k16h16) (joinK (d:=17) (joinN (d:=603) rangeextraS575k17h17 rangeextraS604k17h17) (joinN (d:=603) rangeextraS575k18h18 rangeextraS604k18h18))))
end ShortBound.SpurExtraCheck
namespace ShortBound.SpurExtraForceCheck
theorem force575 : Section false 575 631 14 18 :=
  (joinK (d:=16) (joinK (d:=15) (joinK (d:=14) rangeextraP575k14h14 (joinN (d:=603) rangeextraP575k15h15 rangeextraP604k15h15)) (joinN (d:=589) rangeextraP575k16h16 (joinN (d:=603) rangeextraP590k16h16 rangeextraP604k16h16))) (joinK (d:=17) (joinN (d:=589) (joinN (d:=582) rangeextraP575k17h17 rangeextraP583k17h17) (joinN (d:=603) rangeextraP590k17h17 rangeextraP604k17h17)) (joinN (d:=589) (joinN (d:=582) rangeextraP575k18h18 rangeextraP583k18h18) (joinN (d:=603) rangeextraP590k18h18 rangeextraP604k18h18))))
end ShortBound.SpurExtraForceCheck
namespace ShortBound.SpurExtraLiteCheck
theorem lite575 : Section 575 631 14 18 :=
  (joinK (d:=16) (joinK (d:=15) (joinK (d:=14) (joinN (d:=603) rangeextraL575k14h14 rangeextraL604k14h14) (joinN (d:=589) rangeextraL575k15h15 (joinN (d:=603) rangeextraL590k15h15 rangeextraL604k15h15))) (joinN (d:=589) (joinN (d:=582) rangeextraL575k16h16 rangeextraL583k16h16) (joinN (d:=603) rangeextraL590k16h16 rangeextraL604k16h16))) (joinK (d:=17) (joinN (d:=582) (joinN (d:=578) rangeextraL575k17h17 rangeextraL579k17h17) (joinN (d:=589) rangeextraL583k17h17 (joinN (d:=603) rangeextraL590k17h17 rangeextraL604k17h17))) (joinN (d:=589) rangeextraL575k18h18 (joinN (d:=603) rangeextraL590k18h18 rangeextraL604k18h18))))
end ShortBound.SpurExtraLiteCheck

theorem WorstPoint.Second.crest_extra {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 575 ≤ n) (hM : n ≤ 631) (hk : Y.card ≤ B.card) (hl : B.card ≤ 2*Y.card)
    (hs : B.card ≤ 29) (hY : 10 ≤ Y.card) (hY' : Y.card ≤ 18) : F.card ≤ szabo n := by
  rcases Gram.split h r (by omega) (by omega) with ha|ha
  · by_cases hh : Y.card ≤ 13
    · exact ShortBound.SpurExtraCheck.lower575 h r ha hk hl hs hn hM (by omega) hh
    by_cases hd : (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card
    · exact ShortBound.SpurExtraLiteCheck.lite575 h r ha hd hk hl hs hn hM (by omega) (by omega)
    have hb := WorstPoint.Dawn.dense h r hk (by omega) (lt_of_not_ge hd)
    exact ShortBound.SpurExtraForceCheck.force575 h r ha hb hk hl hs hn hM (by omega) (by omega)
  exact ShortBound.SpurExtraCheck.sparse575 h r ha hk hl hs hn hM (by omega) (by omega)

end Conjectures.Erdos272
