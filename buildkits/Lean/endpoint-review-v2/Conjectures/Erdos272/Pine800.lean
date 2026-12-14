module

public import Conjectures.Erdos272.MapleSmall
public import Conjectures.Erdos272.PineTableW800k8h9
public import Conjectures.Erdos272.PineTableW800k10h11
public import Conjectures.Erdos272.PineTableW800k12h12
public import Conjectures.Erdos272.PineTableW800k13h13
public import Conjectures.Erdos272.PineTableW800k14h14
public import Conjectures.Erdos272.PineTableW800k15h15
public import Conjectures.Erdos272.PineTableW800k16h16
public import Conjectures.Erdos272.PineTableW800k17h17
public import Conjectures.Erdos272.PineTableW807k17h17
public import Conjectures.Erdos272.PineTableW813k17h17
public import Conjectures.Erdos272.PineTableW825k17h17
public import Conjectures.Erdos272.PineTableW800k18h18
public import Conjectures.Erdos272.PineTableW807k18h18
public import Conjectures.Erdos272.PineTableW813k18h18
public import Conjectures.Erdos272.PineTableW825k18h18
public import Conjectures.Erdos272.PineTableW800k19h19
public import Conjectures.Erdos272.PineTableW807k19h19
public import Conjectures.Erdos272.PineTableW813k19h19
public import Conjectures.Erdos272.PineTableW825k19h19
public import Conjectures.Erdos272.PineTableW800k20h20
public import Conjectures.Erdos272.PineTableW813k20h20
public import Conjectures.Erdos272.PineTableW825k20h20
public import Conjectures.Erdos272.PineTableW800k21h21
public import Conjectures.Erdos272.PineTableW825k21h21
public import Conjectures.Erdos272.PineTableW800k22h22
public import Conjectures.Erdos272.PineTableW800k23h23
public import Conjectures.Erdos272.PineTableW825k23h23
public import Conjectures.Erdos272.PineTableW800k24h26
public import Conjectures.Erdos272.PineTableW800k27h31
public import Conjectures.Erdos272.PineTableW800k32h50
public import Conjectures.Erdos272.PineTableS800k8h9
public import Conjectures.Erdos272.PineTableS800k10h12
public import Conjectures.Erdos272.PineTableS800k13h14
public import Conjectures.Erdos272.PineTableS800k15h15
public import Conjectures.Erdos272.PineTableS800k16h16
public import Conjectures.Erdos272.PineTableS800k17h17
public import Conjectures.Erdos272.PineTableS800k18h18
public import Conjectures.Erdos272.PineTableS800k19h19
public import Conjectures.Erdos272.PineTableS800k20h20
public import Conjectures.Erdos272.PineTableS800k21h21
public import Conjectures.Erdos272.PineTableS800k22h22
public import Conjectures.Erdos272.PineTableS800k23h23
public import Conjectures.Erdos272.PineTableS800k24h26
public import Conjectures.Erdos272.PineTableS800k27h31
public import Conjectures.Erdos272.PineTableS800k32h50

/-! The tight two-witness case on boards from 800 through 849. -/

@[expose] public section
namespace Conjectures.Erdos272
open ShortBound.PineCheck
open WorstPoint

set_option maxRecDepth 36000
set_option maxHeartbeats 1200000

theorem pineWide800 : Section false 800 849 8 50 :=
  (joinK (d:=18) (joinK (d:=16) (joinK (d:=12) (joinK (d:=9) rangeW800k8h9 (joinK (d:=11) rangeW800k10h11 rangeW800k12h12)) (joinK (d:=14) (joinK (d:=13) rangeW800k13h13 rangeW800k14h14) (joinK (d:=15) rangeW800k15h15 rangeW800k16h16))) (joinK (d:=17) (joinN (d:=812) (joinN (d:=806) rangeW800k17h17 rangeW807k17h17) (joinN (d:=824) rangeW813k17h17 rangeW825k17h17)) (joinN (d:=812) (joinN (d:=806) rangeW800k18h18 rangeW807k18h18) (joinN (d:=824) rangeW813k18h18 rangeW825k18h18)))) (joinK (d:=20) (joinK (d:=19) (joinN (d:=812) (joinN (d:=806) rangeW800k19h19 rangeW807k19h19) (joinN (d:=824) rangeW813k19h19 rangeW825k19h19)) (joinN (d:=812) rangeW800k20h20 (joinN (d:=824) rangeW813k20h20 rangeW825k20h20))) (joinK (d:=22) (joinK (d:=21) (joinN (d:=824) rangeW800k21h21 rangeW825k21h21) rangeW800k22h22) (joinK (d:=23) (joinN (d:=824) rangeW800k23h23 rangeW825k23h23) (joinK (d:=26) rangeW800k24h26 (joinK (d:=31) rangeW800k27h31 rangeW800k32h50))))))

theorem pineSparse800 : Section true 800 849 8 50 :=
  (joinK (d:=18) (joinK (d:=14) (joinK (d:=9) rangeS800k8h9 (joinK (d:=12) rangeS800k10h12 rangeS800k13h14)) (joinK (d:=16) (joinK (d:=15) rangeS800k15h15 rangeS800k16h16) (joinK (d:=17) rangeS800k17h17 rangeS800k18h18))) (joinK (d:=22) (joinK (d:=20) (joinK (d:=19) rangeS800k19h19 rangeS800k20h20) (joinK (d:=21) rangeS800k21h21 rangeS800k22h22)) (joinK (d:=26) (joinK (d:=23) rangeS800k23h23 rangeS800k24h26) (joinK (d:=31) rangeS800k27h31 rangeS800k32h50))))

theorem WorstPoint.Second.pine800 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 800 ≤ n) (hM : n ≤ 849) (hk : Y.card ≤ B.card) (hl : B.card*2 ≤ Y.card*3)
    (hs : 50*B.card ≤ 3*n) (hY : 2 ≤ Y.card) : F.card ≤ szabo n := by
  by_cases he : Y.card ≤ 7
  · exact r.maple_small h (by omega) (by omega) hk (by omega) hs hY he
  rcases Gram.split h r (by omega) (by omega) with ha|ha
  · exact pineWide800 h r ha hk hl hs hn hM (by omega) (by omega)
  exact pineSparse800 h r ha hk hl hs hn hM (by omega) (by omega)

end Conjectures.Erdos272
