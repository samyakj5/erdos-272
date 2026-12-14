module

public import Conjectures.Erdos272.GlenSix
public import Conjectures.Erdos272.GlenTableMini425k6v21
public import Conjectures.Erdos272.GlenTableMini400k6v21
public import Conjectures.Erdos272.GlenTableMini400k6v37
public import Conjectures.Erdos272.GlenTableMini400k7v21
public import Conjectures.Erdos272.GlenTableMini400k7v37
public import Conjectures.Erdos272.GlenTableMini400k8v21
public import Conjectures.Erdos272.GlenTableMini400k8v37
public import Conjectures.Erdos272.GlenTableMini400k8v17
public import Conjectures.Erdos272.GlenTableMini400k9v21
public import Conjectures.Erdos272.GlenTableMini400k9v37
public import Conjectures.Erdos272.GlenTableMini400k9v19
public import Conjectures.Erdos272.WeldTableGlenS400k6h6
public import Conjectures.Erdos272.WeldTableGlenS400k7h7
public import Conjectures.Erdos272.WeldTableGlenW400k7h7
public import Conjectures.Erdos272.WeldTableGlenS400k8h8
public import Conjectures.Erdos272.WeldTableGlenW400k8h8
public import Conjectures.Erdos272.WeldTableGlenS400k9h9
public import Conjectures.Erdos272.WeldTableGlenW400k9h9

/-! Small second witnesses on boards from 400 to 449. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


open WorstPoint ShortBound.Glen ShortBound.WeldCheck
set_option maxRecDepth 28000
set_option maxHeartbeats 3500000

theorem WorstPoint.Second.harbor_mini {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 400 ≤ n) (hM : n ≤ 449) (hk : Y.card ≤ B.card)
    (hl : B.card ≤ 2*Y.card ∨ 8 ≤ Y.card ∨ (6 ≤ Y.card ∧ 21 ≤ B.card))
    (hs : B.card ≤ 39) (hY : 2 ≤ Y.card) (hY' : Y.card ≤ 9) : F.card ≤ szabo n := by
  by_cases he : Y.card ≤ 5
  · exact r.harbor_small h hn hM hk (by omega) (by omega) hY he
  by_cases hw : B.card ≤ 2*Y.card
  · have hr : 10000*B.card ≤ 640*n := by omega
    rcases Gram.split h r (by omega) (by omega) with ha|ha
    · by_cases h6 : Y.card ≤ 6
      · exact r.glen_six h ha hk (by omega) hw hn hM
      exact (joinK (d:=8) (joinK (d:=7) rangeGlenW400k7h7 rangeGlenW400k8h8) rangeGlenW400k9h9)
        h r ha hk hw hr hn hM (by omega) hY'
    exact (joinK (d:=8) (joinK (d:=7) (joinK (d:=6) rangeGlenS400k6h6 rangeGlenS400k7h7)
      rangeGlenS400k8h8) rangeGlenS400k9h9) h r ha hk hw hr hn hM (by omega) hY'
  by_cases h6 : Y.card ≤ 6
  · by_cases hv : B.card ≤ 36
    · by_cases hn' : n ≤ 424
      · exact rangeMini400k6v21 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact rangeMini425k6v21 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact rangeMini400k6v37 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h7 : Y.card ≤ 7
  · by_cases hv : B.card ≤ 36
    · exact rangeMini400k7v21 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact rangeMini400k7v37 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h8 : Y.card ≤ 8
  · by_cases hu : B.card ≤ 20
    · exact rangeMini400k8v17 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases hv : B.card ≤ 36
    · exact rangeMini400k8v21 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact rangeMini400k8v37 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hu : B.card ≤ 20
  · exact rangeMini400k9v19 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hv : B.card ≤ 36
  · exact rangeMini400k9v21 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact rangeMini400k9v37 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end
end Conjectures.Erdos272
