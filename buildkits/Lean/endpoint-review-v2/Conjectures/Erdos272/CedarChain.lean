module

public import Conjectures.Erdos272.CedarApply

/-! Assemble numerical descent certificates over size and board intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.CedarCheck
open Mid (Policy Step)
open GramCheck (level)
open WorstPoint
variable {lift : Bool} {b : Policy} {k H d l t r N M u p P : ℕ}

def ChainAt (lift : Bool) (b : Policy) (k H d : ℕ) := ∃ xs : List Step, valid lift b k H d xs = true

theorem ChainAt.cons (u : entry lift b k H d l t r = true) (v : ChainAt lift b k H l) :
    ChainAt lift b k H d := by
  obtain ⟨xs,hxs⟩ := v
  exact ⟨(l,t,r)::xs,by simp only [valid,u,hxs,Bool.or_true,Bool.and_true]⟩

theorem ChainAt.endAt (u : entry lift b k H d 0 t r = true) : ChainAt lift b k H d :=
  ⟨[(0,t,r)],by simp [valid,u]⟩

def Section (lift : Bool) (N M k H : ℕ) :=
  ∀ {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}, Witness F n c B → Second F c x Y →
    Gram.Case lift F n Y.card → Y.card ≤ B.card → B.card*5 ≤ Y.card*8 →
    50*B.card ≤ 3*n → N ≤ n → n ≤ M → k ≤ Y.card → Y.card ≤ H → F.card ≤ szabo n

theorem section_of (hv : Covers lift ⟨N,M,8,5,p,u,false⟩ k H)
    (hp : hitToll ⟨N,M,8,5,p,u,false⟩ (level lift H))
    (hg : Gram.checkGain lift k P N (M+1-N) = true)
    (hc : 4*u*M+5200000 ≤ 344000*M+P*1000 ∧ 86000 ≤ u)
    (hj : 4 ≤ k ∧ 150 ≤ N ∧ M ≤ 1319) : Section lift N M k H := by
  intro n F c x B Y h r hcase hk hl hs hlo hhi hy hY
  exact r.cedar_tight (b₀:=⟨N,M,8,5,p,u,false⟩) h hcase (by omega) (by omega) hk hl
    ⟨k,H,hy,hY,hv⟩ rfl hj.2.1 hlo hhi hp (GramCheck.level_mono lift hY) hs (by decide : (5:ℕ) ≤ 8 ∧ 8 ≤ 2*5 ∧ 0 < (5:ℕ))
    ⟨P,k,hj.1,hy,hg,hc⟩

theorem joinN (hp : Section lift N d k H) (hq : Section lift (d+1) M k H) :
    Section lift N M k H := by
  intro n F c x B Y h r hcase hk hl hs hlo hhi hy hY
  by_cases he : n ≤ d
  · exact hp h r hcase hk hl hs hlo he hy hY
  exact hq h r hcase hk hl hs (by omega) hhi hy hY

theorem joinK (hp : Section lift N M k d) (hq : Section lift N M (d+1) H) :
    Section lift N M k H := by
  intro n F c x B Y h r hcase hk hl hs hlo hhi hy hY
  by_cases he : Y.card ≤ d
  · exact hp h r hcase hk hl hs hlo hhi hy he
  exact hq h r hcase hk hl hs hlo hhi (by omega) hY
end ShortBound.CedarCheck
end
end Conjectures.Erdos272
