module

public import Conjectures.Erdos272.CanalApply

/-! Assemble numerical descent certificates over size and board intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.CanalCheck
open Mid (Policy Step)
open CanalCheck (Covers)
open GramCheck (level)
open WorstPoint
variable {lift : Bool} {b : Policy} {k H d l t r N M u p P R δ : ℕ}

def Section (lift : Bool) (R δ N M k H : ℕ) :=
  ∀ {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}, Witness F n c B → Second F c x Y →
    Gram.Case false F n Y.card → LagoonShift.Support false F Y.card 2 → ShortBound.Canal.Condition lift F Y.card → Y.card ≤ B.card → Y.card ≤ 43 → B.card ≤ Y.card+R → (δ=0 ∨ level false Y.card+δ ≤ B.card) → N ≤ n → n ≤ M → k ≤ Y.card → Y.card ≤ H → F.card ≤ szabo n

theorem section_of (hv : Covers lift ⟨N,M,(H+R),δ,p,u,false⟩ k H)
    (hp : crestToll ⟨N,M,(H+R),δ,p,u,false⟩ (level false H+δ))
    (hg : Gram.checkGain (!lift) (if lift then k else k-1) P N (M+1-N) = true)
    (hc : 4*u*M+5060000 ≤ 344000*M+P*1000 ∧ 86000 ≤ u)
    (hj : 9 ≤ k ∧ 300 ≤ N ∧ M ≤ 368) : Section lift R δ N M k H := by
  intro n F c x B Y h r hcase hproof hdense hk hs hub hup hlo hhi hy hY
  exact r.canal (b₀:=⟨N,M,(H+R),δ,p,u,false⟩) h hcase hproof hdense (by omega) hj.2.1 (by omega) hk (show B.card ≤ (H+R) by omega)
    ⟨k,H,hy,hY,hv⟩ rfl (show 150 ≤ N by omega) hlo hhi hp (Nat.add_le_add_right (GramCheck.level_mono false hY) _) hup hs
    ⟨P,k,hj.1,hy,hg,hc⟩

theorem joinN (hp : Section lift R δ N d k H) (hq : Section lift R δ (d+1) M k H) :
    Section lift R δ N M k H := by
  intro n F c x B Y h r hcase hproof hdense hk hs hub hup hlo hhi hy hY
  by_cases he : n ≤ d
  · exact hp h r hcase hproof hdense hk hs hub hup hlo he hy hY
  exact hq h r hcase hproof hdense hk hs hub hup (by omega) hhi hy hY

theorem joinK (hp : Section lift R δ N M k d) (hq : Section lift R δ N M (d+1) H) :
    Section lift R δ N M k H := by
  intro n F c x B Y h r hcase hproof hdense hk hs hub hup hlo hhi hy hY
  by_cases he : Y.card ≤ d
  · exact hp h r hcase hproof hdense hk hs hub hup hlo hhi hy he
  exact hq h r hcase hproof hdense hk hs hub hup hlo hhi (by omega) hY
end ShortBound.CanalCheck

end
end Conjectures.Erdos272
