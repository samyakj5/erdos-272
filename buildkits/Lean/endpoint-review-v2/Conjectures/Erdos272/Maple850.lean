module

public import Conjectures.Erdos272.MapleSmall
public import Conjectures.Erdos272.MapleTableW850k8h9
public import Conjectures.Erdos272.MapleTableW850k10h11
public import Conjectures.Erdos272.MapleTableW850k12h13
public import Conjectures.Erdos272.MapleTableW850k14h15
public import Conjectures.Erdos272.MapleTableW850k16h16
public import Conjectures.Erdos272.MapleTableW850k17h17
public import Conjectures.Erdos272.MapleTableW875k17h17
public import Conjectures.Erdos272.MapleTableW850k18h18
public import Conjectures.Erdos272.MapleTableW863k18h18
public import Conjectures.Erdos272.MapleTableW875k18h18
public import Conjectures.Erdos272.MapleTableW850k19h19
public import Conjectures.Erdos272.MapleTableW852k19h19
public import Conjectures.Erdos272.MapleTableW854k19h19
public import Conjectures.Erdos272.MapleTableW857k19h19
public import Conjectures.Erdos272.MapleTableW863k19h19
public import Conjectures.Erdos272.MapleTableW875k19h19
public import Conjectures.Erdos272.MapleTableW850k20h20
public import Conjectures.Erdos272.MapleTableW854k20h20
public import Conjectures.Erdos272.MapleTableW857k20h20
public import Conjectures.Erdos272.MapleTableW863k20h20
public import Conjectures.Erdos272.MapleTableW869k20h20
public import Conjectures.Erdos272.MapleTableW875k20h20
public import Conjectures.Erdos272.MapleTableW888k20h20
public import Conjectures.Erdos272.MapleTableW850k21h21
public import Conjectures.Erdos272.MapleTableW863k21h21
public import Conjectures.Erdos272.MapleTableW875k21h21
public import Conjectures.Erdos272.MapleTableW850k22h22
public import Conjectures.Erdos272.MapleTableW850k23h23
public import Conjectures.Erdos272.MapleTableW850k24h25
public import Conjectures.Erdos272.MapleTableW850k26h28
public import Conjectures.Erdos272.MapleTableW850k29h35
public import Conjectures.Erdos272.MapleTableW850k36h53
public import Conjectures.Erdos272.MapleTableS850k8h11
public import Conjectures.Erdos272.MapleTableS850k12h13
public import Conjectures.Erdos272.MapleTableS850k14h15
public import Conjectures.Erdos272.MapleTableS850k16h16
public import Conjectures.Erdos272.MapleTableS850k17h17
public import Conjectures.Erdos272.MapleTableS850k18h18
public import Conjectures.Erdos272.MapleTableS850k19h19
public import Conjectures.Erdos272.MapleTableS850k20h20
public import Conjectures.Erdos272.MapleTableS850k21h21
public import Conjectures.Erdos272.MapleTableS850k22h22
public import Conjectures.Erdos272.MapleTableS850k23h23
public import Conjectures.Erdos272.MapleTableS850k24h25
public import Conjectures.Erdos272.MapleTableS850k26h28
public import Conjectures.Erdos272.MapleTableS850k29h35
public import Conjectures.Erdos272.MapleTableS850k36h53

/-! The tight two-witness case on boards from 850 through 899. -/

@[expose] public section
namespace Conjectures.Erdos272
open ShortBound.MapleCheck
open WorstPoint

set_option maxRecDepth 36000
set_option maxHeartbeats 1200000

theorem mapleWide850 : Section false 850 899 8 53 :=
  (joinK (d:=19) (joinK (d:=17) (joinK (d:=13) (joinK (d:=9) rangeW850k8h9 (joinK (d:=11) rangeW850k10h11 rangeW850k12h13)) (joinK (d:=16) (joinK (d:=15) rangeW850k14h15 rangeW850k16h16) (joinN (d:=874) rangeW850k17h17 rangeW875k17h17))) (joinK (d:=18) (joinN (d:=862) rangeW850k18h18 (joinN (d:=874) rangeW863k18h18 rangeW875k18h18)) (joinN (d:=856) (joinN (d:=851) rangeW850k19h19 (joinN (d:=853) rangeW852k19h19 rangeW854k19h19)) (joinN (d:=862) rangeW857k19h19 (joinN (d:=874) rangeW863k19h19 rangeW875k19h19))))) (joinK (d:=20) (joinN (d:=862) (joinN (d:=853) rangeW850k20h20 (joinN (d:=856) rangeW854k20h20 rangeW857k20h20)) (joinN (d:=874) (joinN (d:=868) rangeW863k20h20 rangeW869k20h20) (joinN (d:=887) rangeW875k20h20 rangeW888k20h20))) (joinK (d:=22) (joinK (d:=21) (joinN (d:=862) rangeW850k21h21 (joinN (d:=874) rangeW863k21h21 rangeW875k21h21)) rangeW850k22h22) (joinK (d:=25) (joinK (d:=23) rangeW850k23h23 rangeW850k24h25) (joinK (d:=28) rangeW850k26h28 (joinK (d:=35) rangeW850k29h35 rangeW850k36h53))))))

theorem mapleSparse850 : Section true 850 899 8 53 :=
  (joinK (d:=19) (joinK (d:=15) (joinK (d:=11) rangeS850k8h11 (joinK (d:=13) rangeS850k12h13 rangeS850k14h15)) (joinK (d:=17) (joinK (d:=16) rangeS850k16h16 rangeS850k17h17) (joinK (d:=18) rangeS850k18h18 rangeS850k19h19))) (joinK (d:=23) (joinK (d:=21) (joinK (d:=20) rangeS850k20h20 rangeS850k21h21) (joinK (d:=22) rangeS850k22h22 rangeS850k23h23)) (joinK (d:=28) (joinK (d:=25) rangeS850k24h25 rangeS850k26h28) (joinK (d:=35) rangeS850k29h35 rangeS850k36h53))))

theorem WorstPoint.Second.maple850 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 850 ≤ n) (hM : n ≤ 899) (hk : Y.card ≤ B.card) (hl : B.card*5 ≤ Y.card*7)
    (hs : 50*B.card ≤ 3*n) (hY : 2 ≤ Y.card) : F.card ≤ szabo n := by
  by_cases he : Y.card ≤ 7
  · exact r.maple_small h (by omega) hM hk (by omega) hs hY he
  rcases Gram.split h r (by omega) (by omega) with ha|ha
  · exact mapleWide850 h r ha hk hl hs hn hM (by omega) (by omega)
  exact mapleSparse850 h r ha hk hl hs hn hM (by omega) (by omega)

end Conjectures.Erdos272
