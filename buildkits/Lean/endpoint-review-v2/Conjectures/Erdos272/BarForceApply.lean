module

public import Conjectures.Erdos272.CrestToll
public import Conjectures.Erdos272.BarForceTree
public import Conjectures.Erdos272.GramApply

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
open ShortBound.BarForceCheck
open ShortBound.HitCheck (price slotsPrice)
variable {K : ℕ} {a c u : ℤ} {Y : Block} {b₀ : Policy}


variable {lift : Bool}
theorem Second.bar_force (h : Witness F n c B) (r : Second F c u Y) (hcase : Gram.Case lift F n Y.card)
    (hproof : Bar.Support lift F Y.card 2)
    (hdense : WorstPoint.Dawn.Dense F n Y.card)
    (hn : 150 ≤ n) (hN : 400 ≤ b₀.N)
    (hM : n ≤ 499) (hk : Y.card ≤ B.card) (hl : B.card ≤ b₀.ep)
    (tab : ∃ k H, k ≤ Y.card ∧ Y.card ≤ H ∧ BarForceCheck.Covers lift b₀ k H)
    (ho : b₀.lone = false) (hlo : 150 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : crestToll b₀ K) (hK : level lift Y.card ≤ K)
    (hs : B.card ≤ 36)
    (hc : ∃ P k, 4 ≤ k ∧ k ≤ Y.card ∧
       Gram.checkGain lift k P b₀.N (b₀.M+1-b₀.N) = true ∧ 4*b₀.cap*b₀.M+5200000 ≤ 344000*b₀.M+P*1000 ∧
       86000 ≤ b₀.cap) :
    F.card ≤ szabo n := by
  have hw : B.card ≤ n := by omega
  obtain ⟨a,l⟩ := h.main_data (k:=level lift Y.card)
  have g : Inputs lift b₀ n Y.card (ordinary F) (mainRows F (level lift Y.card)) a := by
    refine ⟨l,hlo,hlo',hhi,?_,hN,?_,?_⟩
    · exact fun _ hk' => PairRay.CrestPrime.budget (by omega : 0 < b₀.N) hlo' hhi (hk'.trans hK) hp
    · intro k H t hH hK ht ht'
      have hsub : mainRows F (level lift Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact ⟨c,fun _ hx he => ShortBound.Weld.limit_point h r hsub hx he
        (fun _ hs => l.crooked hs) ht ht' hH hK (by omega) hlo' hhi hM⟩
    · intro k H t Δ α β σ i v hR hband hi hH hk₀ hk₆ ht ht' hk' hu hgate
      have hdata : Data n (level lift k) (ordinary F) (mainRows F (level lift Y.card)) a :=
        { l with big := fun _ hs => (level_mono lift hi).trans (l.big hs) }
      have hsub : mainRows F (level lift Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      by_cases hm : B.card ≤ Bay.cut b₀ i
      · left
        exact ShortBound.Bay.dense_count hR hN hband hdense h r hsub hdata hi hH hk₀ hk₆ hk hw (by omega)
          hlo' hhi hM hm ht ht' hk' hu
      right
      exact Bar.above_bound hproof (by decide) hR hband h r hsub hdata hu hN hlo' hhi hM hl hk₆ hi hH hgate (lt_of_not_ge hm)
  have hw := BarForceCheck.finish g tab ho
  have he := sq_base n
  unfold unit at hw
  unfold szabo
  obtain ⟨P,k,h₃,h₄,h₅,h₆,h₇⟩ := hc
  have ha := r.gram_large h hcase hk h₃ h₄ h₅ hlo' (by omega)
  have hc : 4*b₀.cap*n + 5200000 ≤ 344000*n + P*1000 := by
    nlinarith only [h₆,Nat.mul_le_mul h₇ hhi,hhi,h₇,Nat.mul_le_mul_left b₀.cap hhi,
      Nat.mul_le_mul_left (b₀.M-n) h₇,Nat.sub_add_cancel hhi,congrArg (fun x => b₀.cap*x) (Nat.sub_add_cancel hhi)]
  have hq := Nat.mul_le_mul_right n hc
  rw [add_mul,add_mul,mul_assoc (4*b₀.cap),mul_assoc 344000,← sq,mul_right_comm P] at hq
  omega

end WorstPoint

end
end Conjectures.Erdos272
