module

public import Conjectures.Erdos272.CrestToll
public import Conjectures.Erdos272.CrestTree
public import Conjectures.Erdos272.DawnLite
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
open ShortBound.CrestCheck
open ShortBound.HitCheck (price slotsPrice)
variable {K : ℕ} {a c u : ℤ} {Y : Block} {b₀ : Policy}


theorem Second.crest_lite (h : Witness F n c B) (r : Second F c u Y) (hcase : Gram.Case false F n Y.card)
    (hlite : (WorstPoint.Dawn.lower F Y.card).card ≤ Y.card)
    (hn : 150 ≤ n) (hN : 570 ≤ b₀.N)
    (hM : n ≤ 631) (hk : Y.card ≤ B.card) (hl : B.card*b₀.high ≤ Y.card*b₀.ep)
    (tab : ∃ k H, k ≤ Y.card ∧ Y.card ≤ H ∧ CrestCheck.Covers false b₀ k H)
    (ho : b₀.lone = false) (hlo : 150 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : crestToll b₀ K) (hK : level false Y.card ≤ K)
    (hs : 10000*B.card ≤ 640*n)
    (hr : b₀.high ≤ b₀.ep ∧ b₀.ep ≤ 2*b₀.high ∧ 0 < b₀.high)
    (hc : ∃ P k, 4 ≤ k ∧ k ≤ Y.card ∧
       Gram.checkGain true (k-1) P b₀.N (b₀.M+1-b₀.N) = true ∧ 4*b₀.cap*b₀.M+1450000 ≤ 344000*b₀.M+P*1000 ∧
       86000 ≤ b₀.cap) :
    F.card ≤ szabo n := by
  have hw : B.card ≤ 2*Y.card := by
    apply Nat.le_of_mul_le_mul_right _ hr.2.2
    exact hl.trans ((Nat.mul_le_mul_left _ hr.2.1).trans_eq (by ring))
  have hw' : B.card ≤ Y.card*b₀.ep/b₀.high := (Nat.le_div_iff_mul_le hr.2.2).mpr hl
  have hy := card_pos.mpr (h.good.ne h.many (mem_avoids.mp r.misses).1)
  obtain ⟨a,l⟩ := h.main_data (k:=level false Y.card)
  have g : Inputs false b₀ n Y.card (ordinary F) (mainRows F (level false Y.card)) a := by
    refine ⟨⟨l,hlo,hlo',hhi,?_,?_,?_⟩,hN,?_,?_⟩
    · intro t i hi
      have pay := reach_pair hlo hlo' (by omega) t
      have hsub : mainRows F (level false Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      have he := PairRay.DescentArm.all1319 pay h r hsub hk hw (by omega)
        (by omega : 0 < b₀.N) hlo' (by omega) hi
      have ht := PairRay.DescentArm.twins1319 pay h r hsub hk hw (by omega)
        (by omega : 0 < b₀.N) hlo' (by omega) (by omega : i-1 < Y.card)
      simp only [slotsPrice,price,ho,Bool.false_eq_true,ite_false,min_mul_of_nonneg _ _ (Nat.zero_le n)]
      exact le_min he (ht.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left hw' _))))
    · intro k H t Δ hi hH hk₀ ht ht' hk' hu
      have hdata : Data n (level false k) (ordinary F) (mainRows F (level false Y.card)) a :=
        { l with big := fun _ hs => (level_mono false hi).trans (l.big hs) }
      have hsub : mainRows F (level false Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact Maple.gram_count hcase h r hsub hdata hi hH hk₀ hk hw (by omega)
        hlo hlo' hhi (by omega) hr.2.2 hl ht ht' hk' hu
    · exact fun _ hk' => PairRay.CrestPrime.budget (by omega : 0 < b₀.N) hlo' hhi (hk'.trans hK) hp
    · intro k H t hH hK ht ht'
      have hsub : mainRows F (level false Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact ⟨c,fun _ hx he => ShortBound.Crest.limit_point h r hsub hx he
        (fun _ hs => l.crooked hs) ht ht' hH hK (by omega) hlo' hhi hM⟩
    · intro k H t Δ α β σ hR hband hi hH hk₀ hk₆ ht ht' hk' hu
      have hdata : Data n (level false k) (ordinary F) (mainRows F (level false Y.card)) a :=
        { l with big := fun _ hs => (level_mono false hi).trans (l.big hs) }
      have hsub : mainRows F (level false Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact ShortBound.Crest.gram_count hR hN hband hcase h r hsub hdata hi hH hk₀ hk₆ hk hw (by omega)
        hlo hlo' hhi hM hr.2.2 hl ht ht' hk' hu
  have hw := CrestCheck.finish g tab ho
  have he := sq_base n
  unfold unit at hw
  unfold szabo
  obtain ⟨P,k,h₃,h₄,h₅,h₆,h₇⟩ := hc
  have ha := WorstPoint.Dawn.lite_gain hlite h h₃ h₄ h₅ hlo' (by omega)
  simp only [level,Bool.false_eq_true,ite_false] at hw
  have hc : 4*b₀.cap*n + 1450000 ≤ 344000*n + P*1000 := by
    nlinarith only [h₆,Nat.mul_le_mul h₇ hhi,hhi,h₇,Nat.mul_le_mul_left b₀.cap hhi,
      Nat.mul_le_mul_left (b₀.M-n) h₇,Nat.sub_add_cancel hhi,congrArg (fun x => b₀.cap*x) (Nat.sub_add_cancel hhi)]
  have hq := Nat.mul_le_mul_right n hc
  rw [add_mul,add_mul,mul_assoc (4*b₀.cap),mul_assoc 344000,← sq,mul_right_comm P] at hq
  omega

end WorstPoint

end
end Conjectures.Erdos272
