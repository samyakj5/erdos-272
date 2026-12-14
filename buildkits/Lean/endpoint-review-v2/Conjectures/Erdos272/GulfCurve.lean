module

public import Conjectures.Erdos272.CliffCurveBands
public import Conjectures.Erdos272.GulfLightChain
public import Conjectures.Erdos272.GulfLightTree
public import Conjectures.Erdos272.DawnLite
public import Conjectures.Erdos272.GramApply
public import Conjectures.Erdos272.GulfLightCharge

/-! Application of a table with the refined close-row estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open ShortBound Holes
namespace WorstPoint
open ShortBound.Mid (Policy)
open ShortBound.GramCheck (level level_mono hitPrice)
open ShortBound.GulfLightCheck
open ShortBound.HitCheck (price slotsPrice)
variable {K : ℕ} {a c u : ℤ} {Y : Block} {b₀ : Policy}


theorem Second.gulfCurve (h : Witness F n c B) (r : Second F c u Y) (hcase : Gram.Case false F n Y.card)
    (hproof : LagoonShift.Support false F Y.card 1)
    (hlite : (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card)
    (hn : 150 ≤ n) (hN : 300 ≤ b₀.N)
    (hM : n ≤ 368) (hk : Y.card ≤ B.card) (hl : B.card ≤ b₀.ep)
    (tab : ∃ k H, k ≤ Y.card ∧ Y.card ≤ H ∧ GulfLightCheck.Covers false b₀ k H)
    (ho : b₀.lone = false) (hlo : 150 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : PairRay.Cliff.curveFits b₀ K) (hK : level false Y.card+b₀.high ≤ K)
    (hup : b₀.high=0 ∨ level false Y.card+b₀.high ≤ B.card) (hsize : Y.card ≤ 22)
    (hs : Y.card ≤ 43)
    (hc : ∃ P k, 4 ≤ k ∧ k ≤ Y.card ∧
       Gram.checkGain true (k-1) P b₀.N (b₀.M+1-b₀.N) = true ∧ 4*b₀.cap*b₀.M+1300000 ≤ 344000*b₀.M+P*1000 ∧
       86000 ≤ b₀.cap) :
    F.card ≤ szabo n := by
  obtain ⟨P,k,h₃,h₄,h₅,h₆,h₇⟩ := hc
  have hw : B.card ≤ n := (card_le_card (h.inside (mem_avoids.mp h.misses).1)).trans_eq (card_board n)
  obtain ⟨a,l⟩ := h.main_data (k:=level false Y.card)
  have g : Inputs false b₀ n Y.card (Tidal.fee F n k) (ordinary F) (mainRows F (level false Y.card)) a := by
    refine ⟨l,?_,hlo,hlo',hhi,?_,?_,hN,?_,?_⟩
    · have hG : mainRows F (level false Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      have ha : ordinary F ⊆ F := step_sub Subset.rfl _
      exact Tidal.access h (by omega) hG ha (by omega) (by omega) (by omega)
    · refine ⟨c,h.point,?_⟩
      intro S hS hs
      rcases hup with he|he
      · rw [he,add_zero]
        exact l.big hS
      have hsub : mainRows F (level false Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact he.trans (h.lower S (mem_avoids.mpr ⟨hsub hS,hs⟩))
    · exact fun _ hk' => fun _ ht hu hr => hp.usable hlo' hhi (hk'.trans hK) ht hu hr
    · intro k H t hH hK ht ht'
      have hsub : mainRows F (level false Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact ⟨c,fun _ hx he => ShortBound.Lagoon.limit_point h r hsub hx he
        (fun _ hs => l.crooked hs) ht ht' hH hK (by omega) hlo' hhi hM⟩
    · intro k H t Δ α β σ i v hR hband hi hH hk₀ hk₆ ht ht' hk' hu hgate
      have hdata : Data n (level false k) (ordinary F) (mainRows F (level false Y.card)) a :=
        { l with big := fun _ hs => (level_mono false hi).trans (l.big hs) }
      have hsub : mainRows F (level false Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      by_cases hm : B.card ≤ Lagoon.cut b₀ i
      · left
        exact GulfLightCharge.gram_count hR hN hband hcase h r hsub hdata hi hH hk₀ hk₆ hk hw (by omega)
          hlo hlo' hhi hM hm ht ht' hk' hu
      right
      exact LagoonShift.above_bound hproof (by decide) hR hband h r hsub hdata hu hN hlo' hhi hM hl hk₆ hi hH hgate (lt_of_not_ge hm)
  have hw := GulfLightCheck.finish g tab ho
  have he := sq_base n
  unfold unit at hw
  unfold szabo
  have ha := Tidal.lite_gain hlite h (by omega) (by omega) h₃ h₄ h₅ hlo' (by omega)
  simp only [level,Bool.false_eq_true,ite_false] at hw
  have hc : 4*b₀.cap*n + 1300000 ≤ 344000*n + P*1000 := by
    nlinarith only [h₆,Nat.mul_le_mul h₇ hhi,hhi,h₇,Nat.mul_le_mul_left b₀.cap hhi,
      Nat.mul_le_mul_left (b₀.M-n) h₇,Nat.sub_add_cancel hhi,congrArg (fun x => b₀.cap*x) (Nat.sub_add_cancel hhi)]
  have hq := Nat.mul_le_mul_right n hc
  rw [add_mul,add_mul,mul_assoc (4*b₀.cap),mul_assoc 344000,← sq,mul_right_comm P] at hq
  omega

end WorstPoint

namespace ShortBound.GulfLightRange
open Conjectures.Erdos272.ShortBound.Mid (Policy Step)
open Conjectures.Erdos272.ShortBound.GulfLightCheck (Covers)
open Conjectures.Erdos272.ShortBound.GramCheck (level)
open WorstPoint
variable {b : Policy} {k H d l t r N M u p P R δ : ℕ}

theorem curve_section (hv : Covers false ⟨N,M,(H+R),δ,p,u,false⟩ k H)
    (hp : PairRay.Cliff.curveFits ⟨N,M,(H+R),δ,p,u,false⟩ (level false H+δ))
    (hg : Gram.checkGain true (k-1) P N (M+1-N) = true)
    (hc : 4*u*M+1300000 ≤ 344000*M+P*1000 ∧ 86000 ≤ u)
    (hj : 4 ≤ k ∧ 300 ≤ N ∧ M ≤ 368 ∧ H ≤ 22) : Section R δ N M k H := by
  intro n F c x B Y h r hcase hproof hlite hk hs hub hup hlo hhi hy hY
  exact r.gulfCurve (b₀:=⟨N,M,(H+R),δ,p,u,false⟩) h hcase hproof hlite (by omega) hj.2.1 (by omega) hk (show B.card ≤ (H+R) by omega)
    ⟨k,H,hy,hY,hv⟩ rfl (show 150 ≤ N by omega) hlo hhi hp (Nat.add_le_add_right (GramCheck.level_mono false hY) _) hup (by omega) hs
    ⟨P,k,hj.1,hy,hg,hc⟩

end ShortBound.GulfLightRange

end
end Conjectures.Erdos272
