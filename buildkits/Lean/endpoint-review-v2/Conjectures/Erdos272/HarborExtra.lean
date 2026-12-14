module

public import Conjectures.Erdos272.GlenTableMini422k6v40
public import Conjectures.Erdos272.GlenTableMini407k6v40
public import Conjectures.Erdos272.GlenTableMini407k7v40
public import Conjectures.Erdos272.GlenTableMini407k8v40
public import Conjectures.Erdos272.GlenTableMini407k9v40
public import Conjectures.Erdos272.GlenTableMini407k10v40
public import Conjectures.Erdos272.GlenTableMini407k11v40
public import Conjectures.Erdos272.GlenTableMini407k12v40
public import Conjectures.Erdos272.GlenTableMini407k13v40
public import Conjectures.Erdos272.GlenTableMini407k14v40
public import Conjectures.Erdos272.GlenTableMini407k15v40
public import Conjectures.Erdos272.GlenTableMini407k16v40
public import Conjectures.Erdos272.GlenTableMini407k17v40
public import Conjectures.Erdos272.GlenTableMini407k18v40
public import Conjectures.Erdos272.GlenTableMini407k19v40
public import Conjectures.Erdos272.GlenTableMini407k20v40
public import Conjectures.Erdos272.GlenTableMini407k21v40

/-! Avoiders of sizes forty to forty-four on boards from 407 to 449. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


open WorstPoint ShortBound.Glen
set_option maxRecDepth 28000
set_option maxHeartbeats 3500000

theorem WorstPoint.Second.harbor_extra {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 407 ≤ n) (hM : n ≤ 449) (hk : Y.card ≤ B.card)
    (h₁ : 6 ≤ Y.card) (h₂ : 40 ≤ B.card) (hs : B.card ≤ 44) : F.card ≤ szabo n := by
  by_cases h6 : Y.card ≤ 6
  · by_cases he : n ≤ 421
    · exact rangeMini407k6v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact rangeMini422k6v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h7 : Y.card ≤ 7
  · exact rangeMini407k7v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h8 : Y.card ≤ 8
  · exact rangeMini407k8v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h9 : Y.card ≤ 9
  · exact rangeMini407k9v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h10 : Y.card ≤ 10
  · exact rangeMini407k10v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h11 : Y.card ≤ 11
  · exact rangeMini407k11v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h12 : Y.card ≤ 12
  · exact rangeMini407k12v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h13 : Y.card ≤ 13
  · exact rangeMini407k13v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h14 : Y.card ≤ 14
  · exact rangeMini407k14v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h15 : Y.card ≤ 15
  · exact rangeMini407k15v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h16 : Y.card ≤ 16
  · exact rangeMini407k16v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h17 : Y.card ≤ 17
  · exact rangeMini407k17v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h18 : Y.card ≤ 18
  · exact rangeMini407k18v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h19 : Y.card ≤ 19
  · exact rangeMini407k19v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h20 : Y.card ≤ 20
  · exact rangeMini407k20v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact rangeMini407k21v40 h r hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end
end Conjectures.Erdos272
