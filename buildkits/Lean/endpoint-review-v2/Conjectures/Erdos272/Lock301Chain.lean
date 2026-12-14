module

public import Conjectures.Erdos272.CanalChain
public import Conjectures.Erdos272.Lock301Apply

/-! Assemble numerical descent certificates over size and board intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Lock301Check
open Mid (Policy Step)
open Lock301Check (Covers)
open GramCheck (level)
open WorstPoint
variable {lift : Bool} {b : Policy} {k H d l t r N M u p P R δ : ℕ}

abbrev Section := CanalCheck.Section

theorem section_of (hv : Covers lift ⟨N,M,(H+R),δ,p,u,false⟩ k H)
    (hp : crestToll ⟨N,M,(H+R),δ,p,u,false⟩ (level false H+δ))
    (hg : Gram.checkGain (!lift) (if lift then k else k-1) P N (M+1-N) = true)
    (hc : 4*u*M+5060000 ≤ 344000*M+P*1000 ∧ 86000 ≤ u)
    (hj : 9 ≤ k ∧ 300 ≤ N ∧ M ≤ 301) : Section lift R δ N M k H := by
  intro n F c x B Y h r hcase hproof hdense hk hs hub hup hlo hhi hy hY
  exact r.lock301 (b₀:=⟨N,M,(H+R),δ,p,u,false⟩) h hcase hproof hdense (by omega) hj.2.1 (by omega) hk (show B.card ≤ (H+R) by omega)
    ⟨k,H,hy,hY,hv⟩ rfl (show 150 ≤ N by omega) hlo hhi hp (Nat.add_le_add_right (GramCheck.level_mono false hY) _) hup hs
    ⟨P,k,hj.1,hy,hg,hc⟩

end ShortBound.Lock301Check

end
end Conjectures.Erdos272
