module

public import Conjectures.Erdos272.DawnSmall
public import Conjectures.Erdos272.DawnTableS690k8h9
public import Conjectures.Erdos272.DawnTableS690k10h10
public import Conjectures.Erdos272.DawnTableS690k11h11
public import Conjectures.Erdos272.DawnTableS690k12h12
public import Conjectures.Erdos272.DawnTableS690k13h13
public import Conjectures.Erdos272.DawnTableS690k14h14
public import Conjectures.Erdos272.DawnTableS690k15h15
public import Conjectures.Erdos272.DawnTableS690k16h16
public import Conjectures.Erdos272.DawnTableS690k17h17
public import Conjectures.Erdos272.DawnTableS715k17h17
public import Conjectures.Erdos272.DawnTableS690k18h18
public import Conjectures.Erdos272.DawnTableS715k18h18
public import Conjectures.Erdos272.DawnTableS690k19h19
public import Conjectures.Erdos272.DawnTableS715k19h19
public import Conjectures.Erdos272.DawnTableS690k20h20
public import Conjectures.Erdos272.DawnTableS690k21h21
public import Conjectures.Erdos272.DawnTableS690k22h22
public import Conjectures.Erdos272.DawnTableS690k23h26
public import Conjectures.Erdos272.DawnTableS690k27h31
public import Conjectures.Erdos272.DawnTableS690k32h44
public import Conjectures.Erdos272.DawnTableW690k8h9
public import Conjectures.Erdos272.DawnTableW690k10h10
public import Conjectures.Erdos272.DawnTableW690k11h11
public import Conjectures.Erdos272.DawnTableW690k12h12
public import Conjectures.Erdos272.DawnTableW690k13h13
public import Conjectures.Erdos272.DawnTableW703k13h13
public import Conjectures.Erdos272.DawnTableW715k13h13
public import Conjectures.Erdos272.DawnTableW690k14h14
public import Conjectures.Erdos272.DawnTableW690k15h15
public import Conjectures.Erdos272.DawnTableW690k21h21
public import Conjectures.Erdos272.DawnTableW703k21h21
public import Conjectures.Erdos272.DawnTableW715k21h21
public import Conjectures.Erdos272.DawnTableW690k22h22
public import Conjectures.Erdos272.DawnTableW715k22h22
public import Conjectures.Erdos272.DawnTableW690k23h23
public import Conjectures.Erdos272.DawnTableW690k24h26
public import Conjectures.Erdos272.DawnTableW690k27h31
public import Conjectures.Erdos272.DawnTableW690k32h44
public import Conjectures.Erdos272.DawnTableP690k16h16
public import Conjectures.Erdos272.DawnTableP690k17h17
public import Conjectures.Erdos272.DawnTableP715k17h17
public import Conjectures.Erdos272.DawnTableP690k18h18
public import Conjectures.Erdos272.DawnTableP697k18h18
public import Conjectures.Erdos272.DawnTableP703k18h18
public import Conjectures.Erdos272.DawnTableP715k18h18
public import Conjectures.Erdos272.DawnTableP690k19h19
public import Conjectures.Erdos272.DawnTableP692k19h19
public import Conjectures.Erdos272.DawnTableP694k19h19
public import Conjectures.Erdos272.DawnTableP697k19h19
public import Conjectures.Erdos272.DawnTableP703k19h19
public import Conjectures.Erdos272.DawnTableP715k19h19
public import Conjectures.Erdos272.DawnTableP728k19h19
public import Conjectures.Erdos272.DawnTableP690k20h20
public import Conjectures.Erdos272.DawnTableP697k20h20
public import Conjectures.Erdos272.DawnTableP703k20h20
public import Conjectures.Erdos272.DawnTableP715k20h20
public import Conjectures.Erdos272.DawnTableP728k20h20
public import Conjectures.Erdos272.DawnTableL690k16h16
public import Conjectures.Erdos272.DawnTableL690k17h17
public import Conjectures.Erdos272.DawnTableL697k17h17
public import Conjectures.Erdos272.DawnTableL703k17h17
public import Conjectures.Erdos272.DawnTableL715k17h17
public import Conjectures.Erdos272.DawnTableL690k18h18
public import Conjectures.Erdos272.DawnTableL694k18h18
public import Conjectures.Erdos272.DawnTableL697k18h18
public import Conjectures.Erdos272.DawnTableL703k18h18
public import Conjectures.Erdos272.DawnTableL715k18h18
public import Conjectures.Erdos272.DawnTableL690k19h19
public import Conjectures.Erdos272.DawnTableL692k19h19
public import Conjectures.Erdos272.DawnTableL694k19h19
public import Conjectures.Erdos272.DawnTableL697k19h19
public import Conjectures.Erdos272.DawnTableL703k19h19
public import Conjectures.Erdos272.DawnTableL709k19h19
public import Conjectures.Erdos272.DawnTableL715k19h19
public import Conjectures.Erdos272.DawnTableL728k19h19
public import Conjectures.Erdos272.DawnTableL690k20h20
public import Conjectures.Erdos272.DawnTableL703k20h20
public import Conjectures.Erdos272.DawnTableL715k20h20
public import Conjectures.Erdos272.DawnTableL728k20h20

/-! The tight two-witness estimate for 690 to 739. -/

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 36000
set_option maxHeartbeats 1800000

namespace ShortBound.DawnCheck
theorem lower690 : Section false 690 739 8 15 :=
  (joinK (d:=12) (joinK (d:=10) (joinK (d:=9) rangeW690k8h9 rangeW690k10h10) (joinK (d:=11) rangeW690k11h11 rangeW690k12h12)) (joinK (d:=13) (joinN (d:=702) rangeW690k13h13 (joinN (d:=714) rangeW703k13h13 rangeW715k13h13)) (joinK (d:=14) rangeW690k14h14 rangeW690k15h15)))
theorem upper690 : Section false 690 739 21 44 :=
  (joinK (d:=22) (joinK (d:=21) (joinN (d:=702) rangeW690k21h21 (joinN (d:=714) rangeW703k21h21 rangeW715k21h21)) (joinN (d:=714) rangeW690k22h22 rangeW715k22h22)) (joinK (d:=26) (joinK (d:=23) rangeW690k23h23 rangeW690k24h26) (joinK (d:=31) rangeW690k27h31 rangeW690k32h44)))
theorem sparse690 : Section true 690 739 8 44 :=
  (joinK (d:=17) (joinK (d:=13) (joinK (d:=10) (joinK (d:=9) rangeS690k8h9 rangeS690k10h10) (joinK (d:=11) rangeS690k11h11 (joinK (d:=12) rangeS690k12h12 rangeS690k13h13))) (joinK (d:=15) (joinK (d:=14) rangeS690k14h14 rangeS690k15h15) (joinK (d:=16) rangeS690k16h16 (joinN (d:=714) rangeS690k17h17 rangeS715k17h17)))) (joinK (d:=20) (joinK (d:=18) (joinN (d:=714) rangeS690k18h18 rangeS715k18h18) (joinK (d:=19) (joinN (d:=714) rangeS690k19h19 rangeS715k19h19) rangeS690k20h20)) (joinK (d:=22) (joinK (d:=21) rangeS690k21h21 rangeS690k22h22) (joinK (d:=26) rangeS690k23h26 (joinK (d:=31) rangeS690k27h31 rangeS690k32h44)))))
end ShortBound.DawnCheck
namespace ShortBound.DawnForceCheck
theorem force690 : Section false 690 739 16 20 :=
  (joinK (d:=18) (joinK (d:=17) (joinK (d:=16) rangeP690k16h16 (joinN (d:=714) rangeP690k17h17 rangeP715k17h17)) (joinN (d:=702) (joinN (d:=696) rangeP690k18h18 rangeP697k18h18) (joinN (d:=714) rangeP703k18h18 rangeP715k18h18))) (joinK (d:=19) (joinN (d:=696) (joinN (d:=691) rangeP690k19h19 (joinN (d:=693) rangeP692k19h19 rangeP694k19h19)) (joinN (d:=714) (joinN (d:=702) rangeP697k19h19 rangeP703k19h19) (joinN (d:=727) rangeP715k19h19 rangeP728k19h19))) (joinN (d:=702) (joinN (d:=696) rangeP690k20h20 rangeP697k20h20) (joinN (d:=714) rangeP703k20h20 (joinN (d:=727) rangeP715k20h20 rangeP728k20h20)))))
end ShortBound.DawnForceCheck
namespace ShortBound.DawnLiteCheck
theorem lite690 : Section 690 739 16 20 :=
  (joinK (d:=18) (joinK (d:=17) (joinK (d:=16) rangeL690k16h16 (joinN (d:=702) (joinN (d:=696) rangeL690k17h17 rangeL697k17h17) (joinN (d:=714) rangeL703k17h17 rangeL715k17h17))) (joinN (d:=696) (joinN (d:=693) rangeL690k18h18 rangeL694k18h18) (joinN (d:=702) rangeL697k18h18 (joinN (d:=714) rangeL703k18h18 rangeL715k18h18)))) (joinK (d:=19) (joinN (d:=702) (joinN (d:=693) (joinN (d:=691) rangeL690k19h19 rangeL692k19h19) (joinN (d:=696) rangeL694k19h19 rangeL697k19h19)) (joinN (d:=714) (joinN (d:=708) rangeL703k19h19 rangeL709k19h19) (joinN (d:=727) rangeL715k19h19 rangeL728k19h19))) (joinN (d:=714) (joinN (d:=702) rangeL690k20h20 rangeL703k20h20) (joinN (d:=727) rangeL715k20h20 rangeL728k20h20))))
end ShortBound.DawnLiteCheck

theorem WorstPoint.Second.dawn690 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 690 ≤ n) (hM : n ≤ 739) (hk : Y.card ≤ B.card) (hl : B.card*5 ≤ Y.card*8)
    (hs : 50*B.card ≤ 3*n) (hY : 2 ≤ Y.card) : F.card ≤ szabo n := by
  by_cases he : Y.card ≤ 7
  · exact r.dawn_small h (by omega) (by omega) hk hl hs hY he
  rcases Gram.split h r (by omega) (by omega) with ha|ha
  · by_cases hh : Y.card ≤ 15
    · exact ShortBound.DawnCheck.lower690 h r ha hk hl hs hn hM (by omega) hh
    by_cases hh' : 21 ≤ Y.card
    · exact ShortBound.DawnCheck.upper690 h r ha hk hl hs hn hM hh' (by omega)
    by_cases hd : (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card
    · exact ShortBound.DawnLiteCheck.lite690 h r ha hd hk hl hs hn hM (by omega) (by omega)
    have hb := WorstPoint.Dawn.dense h r hk (by omega) (lt_of_not_ge hd)
    exact ShortBound.DawnForceCheck.force690 h r ha hb hk hl hs hn hM (by omega) (by omega)
  exact ShortBound.DawnCheck.sparse690 h r ha hk hl hs hn hM (by omega) (by omega)

end Conjectures.Erdos272
