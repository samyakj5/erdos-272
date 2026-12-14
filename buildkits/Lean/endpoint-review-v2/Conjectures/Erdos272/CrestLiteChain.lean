module

public import Conjectures.Erdos272.CrestLiteApply

/-! Assemble numerical descent certificates over size and board intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.CrestLiteCheck
open Mid (Policy Step)
open CrestCheck (Covers)
open GramCheck (level)
open WorstPoint
variable {b : Policy} {k H d l t r N M u p P : ℕ}

def Section (N M k H : ℕ) :=
  ∀ {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}, Witness F n c B → Second F c x Y →
    Gram.Case false F n Y.card → (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card → Y.card ≤ B.card → B.card*5 ≤ Y.card*8 →
    10000*B.card ≤ 640*n → N ≤ n → n ≤ M → k ≤ Y.card → Y.card ≤ H → F.card ≤ szabo n

theorem section_of (hv : Covers false ⟨N,M,8,5,p,u,false⟩ k H)
    (hp : crestToll ⟨N,M,8,5,p,u,false⟩ (level false H))
    (hg : Gram.checkGain true (k-1) P N (M+1-N) = true)
    (hc : 4*u*M+1450000 ≤ 344000*M+P*1000 ∧ 86000 ≤ u)
    (hj : 4 ≤ k ∧ 570 ≤ N ∧ M ≤ 631) : Section N M k H := by
  intro n F c x B Y h r hcase hlite hk hl hs hlo hhi hy hY
  exact r.crest_lite (b₀:=⟨N,M,8,5,p,u,false⟩) h hcase hlite (by omega) hj.2.1 (by omega) hk hl
    ⟨k,H,hy,hY,hv⟩ rfl (show 150 ≤ N by omega) hlo hhi hp (GramCheck.level_mono false hY) hs (by decide : (5:ℕ) ≤ 8 ∧ 8 ≤ 2*5 ∧ 0 < (5:ℕ))
    ⟨P,k,hj.1,hy,hg,hc⟩

theorem joinN (hp : Section N d k H) (hq : Section (d+1) M k H) :
    Section N M k H := by
  intro n F c x B Y h r hcase hlite hk hl hs hlo hhi hy hY
  by_cases he : n ≤ d
  · exact hp h r hcase hlite hk hl hs hlo he hy hY
  exact hq h r hcase hlite hk hl hs (by omega) hhi hy hY

theorem joinK (hp : Section N M k d) (hq : Section N M (d+1) H) :
    Section N M k H := by
  intro n F c x B Y h r hcase hlite hk hl hs hlo hhi hy hY
  by_cases he : Y.card ≤ d
  · exact hp h r hcase hlite hk hl hs hlo hhi hy he
  exact hq h r hcase hlite hk hl hs hlo hhi (by omega) hY
end ShortBound.CrestLiteCheck
end
end Conjectures.Erdos272
