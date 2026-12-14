module

public import Conjectures.Erdos272.MapleSmall
public import Conjectures.Erdos272.PineCrownTableW740k8h9
public import Conjectures.Erdos272.PineCrownTableW740k10h11
public import Conjectures.Erdos272.PineCrownTableW740k12h12
public import Conjectures.Erdos272.PineCrownTableW740k13h13
public import Conjectures.Erdos272.PineCrownTableW740k14h14
public import Conjectures.Erdos272.PineCrownTableW740k15h15
public import Conjectures.Erdos272.PineCrownTableW740k16h16
public import Conjectures.Erdos272.PineCrownTableW740k17h17
public import Conjectures.Erdos272.PineCrownTableW770k17h17
public import Conjectures.Erdos272.PineCrownTableW740k18h18
public import Conjectures.Erdos272.PineCrownTableW748k18h18
public import Conjectures.Erdos272.PineCrownTableW755k18h18
public import Conjectures.Erdos272.PineCrownTableW770k18h18
public import Conjectures.Erdos272.PineCrownTableW740k19h19
public import Conjectures.Erdos272.PineCrownTableW741k19h19
public import Conjectures.Erdos272.PineCrownTableW742k19h19
public import Conjectures.Erdos272.PineCrownTableW744k19h19
public import Conjectures.Erdos272.PineCrownTableW748k19h19
public import Conjectures.Erdos272.PineCrownTableW752k19h19
public import Conjectures.Erdos272.PineCrownTableW755k19h19
public import Conjectures.Erdos272.PineCrownTableW763k19h19
public import Conjectures.Erdos272.PineCrownTableW770k19h19
public import Conjectures.Erdos272.PineCrownTableW785k19h19
public import Conjectures.Erdos272.PineCrownTableW740k20h20
public import Conjectures.Erdos272.PineCrownTableW744k20h20
public import Conjectures.Erdos272.PineCrownTableW748k20h20
public import Conjectures.Erdos272.PineCrownTableW755k20h20
public import Conjectures.Erdos272.PineCrownTableW763k20h20
public import Conjectures.Erdos272.PineCrownTableW770k20h20
public import Conjectures.Erdos272.PineCrownTableW785k20h20
public import Conjectures.Erdos272.PineCrownTableW740k21h21
public import Conjectures.Erdos272.PineCrownTableW755k21h21
public import Conjectures.Erdos272.PineCrownTableW770k21h21
public import Conjectures.Erdos272.PineCrownTableW785k21h21
public import Conjectures.Erdos272.PineCrownTableW740k22h22
public import Conjectures.Erdos272.PineCrownTableW770k22h22
public import Conjectures.Erdos272.PineCrownTableW740k23h23
public import Conjectures.Erdos272.PineCrownTableW740k24h26
public import Conjectures.Erdos272.PineCrownTableW740k27h31
public import Conjectures.Erdos272.PineCrownTableW740k32h47
public import Conjectures.Erdos272.PineCrownTableS740k8h9
public import Conjectures.Erdos272.PineCrownTableS740k10h11
public import Conjectures.Erdos272.PineCrownTableS740k12h12
public import Conjectures.Erdos272.PineCrownTableS740k13h13
public import Conjectures.Erdos272.PineCrownTableS740k14h14
public import Conjectures.Erdos272.PineCrownTableS740k15h16
public import Conjectures.Erdos272.PineCrownTableS740k17h17
public import Conjectures.Erdos272.PineCrownTableS740k18h18
public import Conjectures.Erdos272.PineCrownTableS740k19h19
public import Conjectures.Erdos272.PineCrownTableS770k19h19
public import Conjectures.Erdos272.PineCrownTableS740k20h20
public import Conjectures.Erdos272.PineCrownTableS770k20h20
public import Conjectures.Erdos272.PineCrownTableS740k21h21
public import Conjectures.Erdos272.PineCrownTableS740k22h23
public import Conjectures.Erdos272.PineCrownTableS740k24h26
public import Conjectures.Erdos272.PineCrownTableS740k27h31
public import Conjectures.Erdos272.PineCrownTableS740k32h47

/-! The tight two-witness case on boards from 740 through 799. -/

@[expose] public section
namespace Conjectures.Erdos272
open ShortBound.CrownCheck
open WorstPoint

set_option maxRecDepth 36000
set_option maxHeartbeats 1200000

theorem pineWide740 : Section false 740 799 8 47 :=
  (joinK (d:=19) (joinK (d:=18) (joinK (d:=15) (joinK (d:=12) (joinK (d:=9) rangeW740k8h9 (joinK (d:=11) rangeW740k10h11 rangeW740k12h12)) (joinK (d:=13) rangeW740k13h13 (joinK (d:=14) rangeW740k14h14 rangeW740k15h15))) (joinK (d:=17) (joinK (d:=16) rangeW740k16h16 (joinN (d:=769) rangeW740k17h17 rangeW770k17h17)) (joinN (d:=754) (joinN (d:=747) rangeW740k18h18 rangeW748k18h18) (joinN (d:=769) rangeW755k18h18 rangeW770k18h18)))) (joinN (d:=751) (joinN (d:=741) (joinN (d:=740) rangeW740k19h19 rangeW741k19h19) (joinN (d:=743) rangeW742k19h19 (joinN (d:=747) rangeW744k19h19 rangeW748k19h19))) (joinN (d:=762) (joinN (d:=754) rangeW752k19h19 rangeW755k19h19) (joinN (d:=769) rangeW763k19h19 (joinN (d:=784) rangeW770k19h19 rangeW785k19h19))))) (joinK (d:=20) (joinN (d:=754) (joinN (d:=743) rangeW740k20h20 (joinN (d:=747) rangeW744k20h20 rangeW748k20h20)) (joinN (d:=769) (joinN (d:=762) rangeW755k20h20 rangeW763k20h20) (joinN (d:=784) rangeW770k20h20 rangeW785k20h20))) (joinK (d:=21) (joinN (d:=769) (joinN (d:=754) rangeW740k21h21 rangeW755k21h21) (joinN (d:=784) rangeW770k21h21 rangeW785k21h21)) (joinK (d:=23) (joinK (d:=22) (joinN (d:=769) rangeW740k22h22 rangeW770k22h22) rangeW740k23h23) (joinK (d:=26) rangeW740k24h26 (joinK (d:=31) rangeW740k27h31 rangeW740k32h47))))))

theorem pineSparse740 : Section true 740 799 8 47 :=
  (joinK (d:=18) (joinK (d:=13) (joinK (d:=11) (joinK (d:=9) rangeS740k8h9 rangeS740k10h11) (joinK (d:=12) rangeS740k12h12 rangeS740k13h13)) (joinK (d:=16) (joinK (d:=14) rangeS740k14h14 rangeS740k15h16) (joinK (d:=17) rangeS740k17h17 rangeS740k18h18))) (joinK (d:=20) (joinK (d:=19) (joinN (d:=769) rangeS740k19h19 rangeS770k19h19) (joinN (d:=769) rangeS740k20h20 rangeS770k20h20)) (joinK (d:=23) (joinK (d:=21) rangeS740k21h21 rangeS740k22h23) (joinK (d:=26) rangeS740k24h26 (joinK (d:=31) rangeS740k27h31 rangeS740k32h47)))))

theorem WorstPoint.Second.pine740 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 740 ≤ n) (hM : n ≤ 799) (hk : Y.card ≤ B.card) (hl : B.card*5 ≤ Y.card*8)
    (hs : 50*B.card ≤ 3*n) (hY : 2 ≤ Y.card) : F.card ≤ szabo n := by
  by_cases he : Y.card ≤ 7
  · exact r.maple_small h (by omega) (by omega) hk (by omega) hs hY he
  rcases Gram.split h r (by omega) (by omega) with ha|ha
  · exact pineWide740 h r ha hk hl hs hn hM (by omega) (by omega)
  exact pineSparse740 h r ha hk hl hs hn hM (by omega) (by omega)

end Conjectures.Erdos272
