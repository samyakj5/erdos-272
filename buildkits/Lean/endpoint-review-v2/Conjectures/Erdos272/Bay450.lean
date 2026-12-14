module

public import Conjectures.Erdos272.BaySmall
public import Conjectures.Erdos272.BarCases
public import Conjectures.Erdos272.BarTableS450k10h10
public import Conjectures.Erdos272.BarTableS450k11h11
public import Conjectures.Erdos272.BarTableS450k12h12
public import Conjectures.Erdos272.BarTableS450k13h13
public import Conjectures.Erdos272.BarTableS475k13h13
public import Conjectures.Erdos272.BarTableS450k14h14
public import Conjectures.Erdos272.BarTableS475k14h14
public import Conjectures.Erdos272.BarTableS450k15h15
public import Conjectures.Erdos272.BarTableS463k15h15
public import Conjectures.Erdos272.BarTableS475k15h15
public import Conjectures.Erdos272.BarTableS450k16h16
public import Conjectures.Erdos272.BarTableS463k16h16
public import Conjectures.Erdos272.BarTableS475k16h16
public import Conjectures.Erdos272.BarTableS450k17h17
public import Conjectures.Erdos272.BarTableS475k17h17
public import Conjectures.Erdos272.BarTableS450k18h18
public import Conjectures.Erdos272.BarTableS475k18h18
public import Conjectures.Erdos272.BarTableS450k19h19
public import Conjectures.Erdos272.BarTableS450k20h20
public import Conjectures.Erdos272.BarTableS450k21h22
public import Conjectures.Erdos272.BarTableS450k23h26
public import Conjectures.Erdos272.BarTableS450k27h31
public import Conjectures.Erdos272.BarTableS450k32h36
public import Conjectures.Erdos272.BarTableW450k10h10
public import Conjectures.Erdos272.BarTableW450k11h11
public import Conjectures.Erdos272.BarTableW450k12h12
public import Conjectures.Erdos272.BarTableW475k12h12
public import Conjectures.Erdos272.BarTableW450k13h13
public import Conjectures.Erdos272.BarTableW457k13h13
public import Conjectures.Erdos272.BarTableW463k13h13
public import Conjectures.Erdos272.BarTableW475k13h13
public import Conjectures.Erdos272.BarTableW450k21h21
public import Conjectures.Erdos272.BarTableW450k22h23
public import Conjectures.Erdos272.BarTableW450k24h26
public import Conjectures.Erdos272.BarTableW450k27h31
public import Conjectures.Erdos272.BarTableW450k32h36
public import Conjectures.Erdos272.BarTableP450k14h14
public import Conjectures.Erdos272.BarTableP463k14h14
public import Conjectures.Erdos272.BarTableP475k14h14
public import Conjectures.Erdos272.BarTableP450k15h15
public import Conjectures.Erdos272.BarTableP463k15h15
public import Conjectures.Erdos272.BarTableP475k15h15
public import Conjectures.Erdos272.BarTableP450k16h16
public import Conjectures.Erdos272.BarTableP454k16h16
public import Conjectures.Erdos272.BarTableP457k16h16
public import Conjectures.Erdos272.BarTableP463k16h16
public import Conjectures.Erdos272.BarTableP475k16h16
public import Conjectures.Erdos272.BarTableP450k17h17
public import Conjectures.Erdos272.BarTableP454k17h17
public import Conjectures.Erdos272.BarTableP457k17h17
public import Conjectures.Erdos272.BarTableP463k17h17
public import Conjectures.Erdos272.BarTableP475k17h17
public import Conjectures.Erdos272.BarTableP488k17h17
public import Conjectures.Erdos272.BarTableP450k18h18
public import Conjectures.Erdos272.BarTableP463k18h18
public import Conjectures.Erdos272.BarTableP475k18h18
public import Conjectures.Erdos272.BarTableP450k19h19
public import Conjectures.Erdos272.BarTableP475k19h19
public import Conjectures.Erdos272.BarTableP450k20h20
public import Conjectures.Erdos272.BarTableP475k20h20
public import Conjectures.Erdos272.BarTableL450k14h14
public import Conjectures.Erdos272.BarTableL457k14h14
public import Conjectures.Erdos272.BarTableL463k14h14
public import Conjectures.Erdos272.BarTableL475k14h14
public import Conjectures.Erdos272.BarTableL450k15h15
public import Conjectures.Erdos272.BarTableL457k15h15
public import Conjectures.Erdos272.BarTableL463k15h15
public import Conjectures.Erdos272.BarTableL475k15h15
public import Conjectures.Erdos272.BarTableL450k16h16
public import Conjectures.Erdos272.BarTableL454k16h16
public import Conjectures.Erdos272.BarTableL457k16h16
public import Conjectures.Erdos272.BarTableL463k16h16
public import Conjectures.Erdos272.BarTableL475k16h16
public import Conjectures.Erdos272.BarTableL488k16h16
public import Conjectures.Erdos272.BarTableL450k17h17
public import Conjectures.Erdos272.BarTableL454k17h17
public import Conjectures.Erdos272.BarTableL457k17h17
public import Conjectures.Erdos272.BarTableL463k17h17
public import Conjectures.Erdos272.BarTableL475k17h17
public import Conjectures.Erdos272.BarTableL488k17h17
public import Conjectures.Erdos272.BarTableL450k18h18
public import Conjectures.Erdos272.BarTableL463k18h18
public import Conjectures.Erdos272.BarTableL475k18h18
public import Conjectures.Erdos272.BarTableL450k19h19
public import Conjectures.Erdos272.BarTableL475k19h19
public import Conjectures.Erdos272.BarTableL450k20h20
public import Conjectures.Erdos272.BarTableL475k20h20

/-! The tight two-witness estimate for 450 to 499. -/

@[expose] public section
namespace Conjectures.Erdos272
open WorstPoint
set_option maxRecDepth 36000
set_option maxHeartbeats 1800000

namespace ShortBound.BarCheck
theorem lower450 : Section false 450 499 10 13 :=
  (joinK (d:=12) (joinK (d:=11) (joinK (d:=10) rangeW450k10h10 rangeW450k11h11) (joinN (d:=474) rangeW450k12h12 rangeW475k12h12)) (joinN (d:=462) (joinN (d:=456) rangeW450k13h13 rangeW457k13h13) (joinN (d:=474) rangeW463k13h13 rangeW475k13h13)))
theorem upper450 : Section false 450 499 21 36 :=
  (joinK (d:=23) (joinK (d:=21) rangeW450k21h21 rangeW450k22h23) (joinK (d:=26) rangeW450k24h26 (joinK (d:=31) rangeW450k27h31 rangeW450k32h36)))
theorem sparse450 : Section true 450 499 10 36 :=
  (joinK (d:=15) (joinK (d:=13) (joinK (d:=11) (joinK (d:=10) rangeS450k10h10 rangeS450k11h11) (joinK (d:=12) rangeS450k12h12 (joinN (d:=474) rangeS450k13h13 rangeS475k13h13))) (joinK (d:=14) (joinN (d:=474) rangeS450k14h14 rangeS475k14h14) (joinN (d:=462) rangeS450k15h15 (joinN (d:=474) rangeS463k15h15 rangeS475k15h15)))) (joinK (d:=18) (joinK (d:=16) (joinN (d:=462) rangeS450k16h16 (joinN (d:=474) rangeS463k16h16 rangeS475k16h16)) (joinK (d:=17) (joinN (d:=474) rangeS450k17h17 rangeS475k17h17) (joinN (d:=474) rangeS450k18h18 rangeS475k18h18))) (joinK (d:=22) (joinK (d:=19) rangeS450k19h19 (joinK (d:=20) rangeS450k20h20 rangeS450k21h22)) (joinK (d:=26) rangeS450k23h26 (joinK (d:=31) rangeS450k27h31 rangeS450k32h36)))))
end ShortBound.BarCheck
namespace ShortBound.BarForceCheck
theorem force450 : Section false 450 499 14 20 :=
  (joinK (d:=16) (joinK (d:=15) (joinK (d:=14) (joinN (d:=462) rangeP450k14h14 (joinN (d:=474) rangeP463k14h14 rangeP475k14h14)) (joinN (d:=462) rangeP450k15h15 (joinN (d:=474) rangeP463k15h15 rangeP475k15h15))) (joinN (d:=456) (joinN (d:=453) rangeP450k16h16 rangeP454k16h16) (joinN (d:=462) rangeP457k16h16 (joinN (d:=474) rangeP463k16h16 rangeP475k16h16)))) (joinK (d:=17) (joinN (d:=462) (joinN (d:=453) rangeP450k17h17 (joinN (d:=456) rangeP454k17h17 rangeP457k17h17)) (joinN (d:=474) rangeP463k17h17 (joinN (d:=487) rangeP475k17h17 rangeP488k17h17))) (joinK (d:=18) (joinN (d:=462) rangeP450k18h18 (joinN (d:=474) rangeP463k18h18 rangeP475k18h18)) (joinK (d:=19) (joinN (d:=474) rangeP450k19h19 rangeP475k19h19) (joinN (d:=474) rangeP450k20h20 rangeP475k20h20)))))
end ShortBound.BarForceCheck
namespace ShortBound.BarLiteCheck
theorem lite450 : Section 450 499 14 20 :=
  (joinK (d:=16) (joinK (d:=15) (joinK (d:=14) (joinN (d:=462) (joinN (d:=456) rangeL450k14h14 rangeL457k14h14) (joinN (d:=474) rangeL463k14h14 rangeL475k14h14)) (joinN (d:=462) (joinN (d:=456) rangeL450k15h15 rangeL457k15h15) (joinN (d:=474) rangeL463k15h15 rangeL475k15h15))) (joinN (d:=462) (joinN (d:=453) rangeL450k16h16 (joinN (d:=456) rangeL454k16h16 rangeL457k16h16)) (joinN (d:=474) rangeL463k16h16 (joinN (d:=487) rangeL475k16h16 rangeL488k16h16)))) (joinK (d:=17) (joinN (d:=462) (joinN (d:=453) rangeL450k17h17 (joinN (d:=456) rangeL454k17h17 rangeL457k17h17)) (joinN (d:=474) rangeL463k17h17 (joinN (d:=487) rangeL475k17h17 rangeL488k17h17))) (joinK (d:=18) (joinN (d:=462) rangeL450k18h18 (joinN (d:=474) rangeL463k18h18 rangeL475k18h18)) (joinK (d:=19) (joinN (d:=474) rangeL450k19h19 rangeL475k19h19) (joinN (d:=474) rangeL450k20h20 rangeL475k20h20)))))
end ShortBound.BarLiteCheck

theorem WorstPoint.Second.bay450 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 450 ≤ n) (hM : n ≤ 499) (hk : Y.card ≤ B.card) 
    (hl : B.card ≤ 2*Y.card ∨ 10 ≤ Y.card ∨ (6 ≤ Y.card ∧ 23 ≤ B.card) ∨ (9 ≤ Y.card ∧ 21 ≤ B.card))
    (hs : B.card ≤ 36) (hY : 2 ≤ Y.card) : F.card ≤ szabo n := by
  by_cases he : Y.card ≤ 9
  · exact r.bay_small h hn hM hk hl hs hY he
  rcases ShortBound.Bar.divide h r (by omega) (by omega) with ⟨ha,hh₀⟩|ha
  · by_cases hh : Y.card ≤ 13
    · exact ShortBound.BarCheck.lower450 h r ha (fun _ => hh₀) hk hs hn hM (by omega) hh
    by_cases hh' : 21 ≤ Y.card
    · exact ShortBound.BarCheck.upper450 h r ha (fun _ => hh₀) hk hs hn hM hh' (by omega)
    by_cases hd : (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card
    · exact ShortBound.BarLiteCheck.lite450 h r ha (fun _ => hh₀) hd hk hs hn hM (by omega) (by omega)
    have hb := WorstPoint.Dawn.dense h r hk (by omega) (lt_of_not_ge hd)
    exact ShortBound.BarForceCheck.force450 h r ha (fun _ => ShortBound.Bar.dense h (by omega) (lt_of_not_ge hd)) hb hk hs hn hM (by omega) (by omega)
  exact ShortBound.BarCheck.sparse450 h r ha (by intro he'; contradiction) hk hs hn hM (by omega) (by omega)

end Conjectures.Erdos272
