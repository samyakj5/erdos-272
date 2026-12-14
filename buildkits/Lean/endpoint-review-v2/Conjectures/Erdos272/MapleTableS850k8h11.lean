module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 8 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k8h11 : Mid.Policy := ⟨850, 899, 7, 5, 5749, 89632, false⟩

private theorem gainS850k8h11 : WorstPoint.Gram.checkGain true 8 18263 850 50 = true := by
  decide +kernel

private theorem tollS850k8h11 : WorstPoint.hitToll policyS850k8h11 12 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k8h11_0 : entry true policyS850k8h11 8 11 254000 45663 1 1 = true := by
  decide +kernel

private theorem partS850k8h11_1 : entry true policyS850k8h11 8 11 45663 34296 2 999 = true := by
  decide +kernel

private theorem partS850k8h11_2 : entry true policyS850k8h11 8 11 34296 26257 2 999 = true := by
  decide +kernel

private theorem partS850k8h11_3 : entry true policyS850k8h11 8 11 26257 20763 2 999 = true := by
  decide +kernel

private theorem partS850k8h11_4 : entry true policyS850k8h11 8 11 20763 16808 2 999 = true := by
  decide +kernel

private theorem partS850k8h11_5 : entry true policyS850k8h11 8 11 16808 11727 2 999 = true := by
  decide +kernel

private theorem partS850k8h11_6 : entry true policyS850k8h11 8 11 11727 5036 2 999 = true := by
  decide +kernel

private theorem partS850k8h11_7 : entry true policyS850k8h11 8 11 5036 0 2 999 = true := by
  decide +kernel

private theorem coverS850k8h11 : Covers true policyS850k8h11 8 11 :=
  ChainAt.cons partS850k8h11_0 (ChainAt.cons partS850k8h11_1 (ChainAt.cons partS850k8h11_2 (ChainAt.cons partS850k8h11_3 (ChainAt.cons partS850k8h11_4 (ChainAt.cons partS850k8h11_5 (ChainAt.cons partS850k8h11_6 (ChainAt.endAt partS850k8h11_7)))))))

theorem rangeS850k8h11 : Section true 850 899 8 11 :=
  section_of (p:=5749) (u:=89632) (P:=18263) coverS850k8h11 tollS850k8h11 gainS850k8h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
