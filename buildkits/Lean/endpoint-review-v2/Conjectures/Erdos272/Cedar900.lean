module

public import Conjectures.Erdos272.CedarSmall
public import Conjectures.Erdos272.CedarTableW900k9h11
public import Conjectures.Erdos272.CedarTableW900k12h13
public import Conjectures.Erdos272.CedarTableW900k14h15
public import Conjectures.Erdos272.CedarTableW900k16h16
public import Conjectures.Erdos272.CedarTableW900k17h17
public import Conjectures.Erdos272.CedarTableW950k17h17
public import Conjectures.Erdos272.CedarTableW900k18h18
public import Conjectures.Erdos272.CedarTableW950k18h18
public import Conjectures.Erdos272.CedarTableW900k19h19
public import Conjectures.Erdos272.CedarTableW913k19h19
public import Conjectures.Erdos272.CedarTableW925k19h19
public import Conjectures.Erdos272.CedarTableW950k19h19
public import Conjectures.Erdos272.CedarTableW900k20h20
public import Conjectures.Erdos272.CedarTableW913k20h20
public import Conjectures.Erdos272.CedarTableW925k20h20
public import Conjectures.Erdos272.CedarTableW950k20h20
public import Conjectures.Erdos272.CedarTableW900k21h21
public import Conjectures.Erdos272.CedarTableW925k21h21
public import Conjectures.Erdos272.CedarTableW950k21h21
public import Conjectures.Erdos272.CedarTableW900k22h22
public import Conjectures.Erdos272.CedarTableW925k22h22
public import Conjectures.Erdos272.CedarTableW950k22h22
public import Conjectures.Erdos272.CedarTableW900k23h23
public import Conjectures.Erdos272.CedarTableW913k23h23
public import Conjectures.Erdos272.CedarTableW925k23h23
public import Conjectures.Erdos272.CedarTableW950k23h23
public import Conjectures.Erdos272.CedarTableW900k24h24
public import Conjectures.Erdos272.CedarTableW902k24h24
public import Conjectures.Erdos272.CedarTableW904k24h24
public import Conjectures.Erdos272.CedarTableW907k24h24
public import Conjectures.Erdos272.CedarTableW910k24h24
public import Conjectures.Erdos272.CedarTableW913k24h24
public import Conjectures.Erdos272.CedarTableW916k24h24
public import Conjectures.Erdos272.CedarTableW919k24h24
public import Conjectures.Erdos272.CedarTableW925k24h24
public import Conjectures.Erdos272.CedarTableW938k24h24
public import Conjectures.Erdos272.CedarTableW950k24h24
public import Conjectures.Erdos272.CedarTableW975k24h24
public import Conjectures.Erdos272.CedarTableW900k25h25
public import Conjectures.Erdos272.CedarTableW950k25h25
public import Conjectures.Erdos272.CedarTableW900k26h28
public import Conjectures.Erdos272.CedarTableW900k29h35
public import Conjectures.Erdos272.CedarTableW900k36h59
public import Conjectures.Erdos272.CedarTableS900k9h11
public import Conjectures.Erdos272.CedarTableS900k12h13
public import Conjectures.Erdos272.CedarTableS900k14h15
public import Conjectures.Erdos272.CedarTableS900k16h16
public import Conjectures.Erdos272.CedarTableS900k17h17
public import Conjectures.Erdos272.CedarTableS900k18h18
public import Conjectures.Erdos272.CedarTableS900k19h19
public import Conjectures.Erdos272.CedarTableS950k19h19
public import Conjectures.Erdos272.CedarTableS900k20h20
public import Conjectures.Erdos272.CedarTableS950k20h20
public import Conjectures.Erdos272.CedarTableS900k21h21
public import Conjectures.Erdos272.CedarTableS950k21h21
public import Conjectures.Erdos272.CedarTableS900k22h22
public import Conjectures.Erdos272.CedarTableS950k22h22
public import Conjectures.Erdos272.CedarTableS900k23h23
public import Conjectures.Erdos272.CedarTableS925k23h23
public import Conjectures.Erdos272.CedarTableS950k23h23
public import Conjectures.Erdos272.CedarTableS900k24h24
public import Conjectures.Erdos272.CedarTableS950k24h24
public import Conjectures.Erdos272.CedarTableS900k25h25
public import Conjectures.Erdos272.CedarTableS900k26h28
public import Conjectures.Erdos272.CedarTableS900k29h35
public import Conjectures.Erdos272.CedarTableS900k36h59

/-! The tight two-witness case on boards from 900 through 999. -/

@[expose] public section
namespace Conjectures.Erdos272
open ShortBound.CedarCheck
open WorstPoint

set_option maxRecDepth 36000
set_option maxHeartbeats 1200000

theorem cedarWide900 : Section false 900 999 9 59 :=
  (joinK (d:=22) (joinK (d:=19) (joinK (d:=17) (joinK (d:=15) (joinK (d:=11) rangeW900k9h11 (joinK (d:=13) rangeW900k12h13 rangeW900k14h15)) (joinK (d:=16) rangeW900k16h16 (joinN (d:=949) rangeW900k17h17 rangeW950k17h17))) (joinK (d:=18) (joinN (d:=949) rangeW900k18h18 rangeW950k18h18) (joinN (d:=924) (joinN (d:=912) rangeW900k19h19 rangeW913k19h19) (joinN (d:=949) rangeW925k19h19 rangeW950k19h19)))) (joinK (d:=20) (joinN (d:=924) (joinN (d:=912) rangeW900k20h20 rangeW913k20h20) (joinN (d:=949) rangeW925k20h20 rangeW950k20h20)) (joinK (d:=21) (joinN (d:=924) rangeW900k21h21 (joinN (d:=949) rangeW925k21h21 rangeW950k21h21)) (joinN (d:=924) rangeW900k22h22 (joinN (d:=949) rangeW925k22h22 rangeW950k22h22))))) (joinK (d:=24) (joinK (d:=23) (joinN (d:=924) (joinN (d:=912) rangeW900k23h23 rangeW913k23h23) (joinN (d:=949) rangeW925k23h23 rangeW950k23h23)) (joinN (d:=915) (joinN (d:=906) (joinN (d:=901) rangeW900k24h24 (joinN (d:=903) rangeW902k24h24 rangeW904k24h24)) (joinN (d:=909) rangeW907k24h24 (joinN (d:=912) rangeW910k24h24 rangeW913k24h24))) (joinN (d:=937) (joinN (d:=918) rangeW916k24h24 (joinN (d:=924) rangeW919k24h24 rangeW925k24h24)) (joinN (d:=949) rangeW938k24h24 (joinN (d:=974) rangeW950k24h24 rangeW975k24h24))))) (joinK (d:=25) (joinN (d:=949) rangeW900k25h25 rangeW950k25h25) (joinK (d:=28) rangeW900k26h28 (joinK (d:=35) rangeW900k29h35 rangeW900k36h59)))))

theorem cedarSparse900 : Section true 900 999 9 59 :=
  (joinK (d:=21) (joinK (d:=18) (joinK (d:=15) (joinK (d:=11) rangeS900k9h11 (joinK (d:=13) rangeS900k12h13 rangeS900k14h15)) (joinK (d:=16) rangeS900k16h16 (joinK (d:=17) rangeS900k17h17 rangeS900k18h18))) (joinK (d:=19) (joinN (d:=949) rangeS900k19h19 rangeS950k19h19) (joinK (d:=20) (joinN (d:=949) rangeS900k20h20 rangeS950k20h20) (joinN (d:=949) rangeS900k21h21 rangeS950k21h21)))) (joinK (d:=23) (joinK (d:=22) (joinN (d:=949) rangeS900k22h22 rangeS950k22h22) (joinN (d:=924) rangeS900k23h23 (joinN (d:=949) rangeS925k23h23 rangeS950k23h23))) (joinK (d:=25) (joinK (d:=24) (joinN (d:=949) rangeS900k24h24 rangeS950k24h24) rangeS900k25h25) (joinK (d:=28) rangeS900k26h28 (joinK (d:=35) rangeS900k29h35 rangeS900k36h59)))))

theorem WorstPoint.Second.cedar900 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 900 ≤ n) (hM : n ≤ 999) (hk : Y.card ≤ B.card) (hl : B.card*5 ≤ Y.card*8)
    (hs : 50*B.card ≤ 3*n) (hY : 2 ≤ Y.card) : F.card ≤ szabo n := by
  by_cases he : Y.card ≤ 8
  · exact r.cedar_small h hn hM hk hl hs hY he
  rcases Gram.split h r (by omega) (by omega) with ha|ha
  · exact cedarWide900 h r ha hk hl hs hn hM (by omega) (by omega)
  exact cedarSparse900 h r ha hk hl hs hn hM (by omega) (by omega)

end Conjectures.Erdos272
