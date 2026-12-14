module

public import Conjectures.Erdos272.ShoalChain
public import Conjectures.Erdos272.CanalChain
public import Conjectures.Erdos272.BarCases

/-! Combine adjacent second-witness ranges. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound
open Holes WorstPoint
variable {k H R d δ N M : ℕ} {lift : Bool}

theorem ShoalCheck.joinH (hp : ShoalCheck.Section true d δ N M k H)
    (hq : ShoalCheck.Section true R d N M k H) :
    ShoalCheck.Section true R δ N M k H := by
  intro n F c x B Y h r hcase hproof hk hs hub hup hlo hhi hy hY
  by_cases he : B.card ≤ Y.card+d
  · exact hp h r hcase hproof hk hs he hup hlo hhi hy hY
  exact hq h r hcase hproof hk hs hub (.inr (by change Y.card+1+d ≤ B.card; omega)) hlo hhi hy hY

theorem CanalCheck.joinH (hp : CanalCheck.Section lift d δ N M k H)
    (hq : CanalCheck.Section lift R (d+1) N M k H) :
    CanalCheck.Section lift R δ N M k H := by
  intro n F c x B Y h r hcase hproof hdense hk hs hub hup hlo hhi hy hY
  by_cases he : B.card ≤ Y.card+d
  · exact hp h r hcase hproof hdense hk hs he hup hlo hhi hy hY
  exact hq h r hcase hproof hdense hk hs hub (.inr (by change Y.card+(d+1) ≤ B.card; omega)) hlo hhi hy hY

end ShortBound
end
end Conjectures.Erdos272
