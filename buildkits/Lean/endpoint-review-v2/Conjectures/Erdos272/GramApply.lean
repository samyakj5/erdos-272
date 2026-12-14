module

public import Conjectures.Erdos272.DescentGramCost
public import Conjectures.Erdos272.HitApply

/-! Use the improved overlap alternative or the sparse layer in the height descent. -/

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
open ShortBound.GramCheck
open ShortBound.HitCheck (price slotsPrice)
variable {K : ℕ} {a c u : ℤ} {Y : Block} {b₀ : Policy}


variable {lift : Bool}
theorem Second.gram_large (h : Witness F n c B) (r : Second F c u Y)
    (hcase : Gram.Case lift F n Y.card) (hk : Y.card ≤ B.card)
    {N k j P : ℕ} (h₃ : 4 ≤ k) (h₄ : k ≤ Y.card) (h₅ : Gram.checkGain lift k P N j = true)
    (hn : N ≤ n) (hu : n < N+j) :
    4000*F.card + 1000*deficit n (ordinary F) + P*n ≤
      1656*n^2 + 4000*n + 4000*(mainRows F (level lift Y.card)).card + 4000 := by
  cases lift with
  | false =>
    have hd := r.short h hk
    have ht := r.hit_pair_tiny h hk (by omega)
    have ha := r.regular_cap h (show 2 ≤ k by omega) h₄ hk
    have hv := Gram.gain_sound h₅ hn hu
    simp only [Bool.false_eq_true,ite_false,level] at hv ⊢
    omega
  | true =>
    change Gram.Sparse F n Y.card at hcase
    exact (hcase.gain h h₃ h₄ h₅ hn hu).trans (Nat.le_add_right ..)

theorem Second.gram_tight (h : Witness F n c B) (r : Second F c u Y) (hcase : Gram.Case lift F n Y.card)
    (hn : 150 ≤ n)
    (hM : n ≤ 1319) (hk : Y.card ≤ B.card) (hl : B.card*b₀.high ≤ Y.card*b₀.ep)
    (tab : ∃ k H, k ≤ Y.card ∧ Y.card ≤ H ∧ GramCheck.Covers lift b₀ k H)
    (ho : b₀.lone = false) (hlo : 150 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : hitToll b₀ K) (hK : level lift Y.card ≤ K)
    (hs : 50*B.card ≤ 3*n)
    (hr : b₀.high ≤ b₀.ep ∧ b₀.ep ≤ 2*b₀.high ∧ 0 < b₀.high)
    (hc : ∃ P k, 4 ≤ k ∧ k ≤ Y.card ∧
       Gram.checkGain lift k P b₀.N (b₀.M+1-b₀.N) = true ∧ 4*b₀.cap*b₀.M+5200000 ≤ 344000*b₀.M+P*1000 ∧
       86000 ≤ b₀.cap) :
    F.card ≤ szabo n := by
  have hw : B.card ≤ 2*Y.card := by
    apply Nat.le_of_mul_le_mul_right _ hr.2.2
    exact hl.trans ((Nat.mul_le_mul_left _ hr.2.1).trans_eq (by ring))
  have hw' : B.card ≤ Y.card*b₀.ep/b₀.high := (Nat.le_div_iff_mul_le hr.2.2).mpr hl
  have hy := card_pos.mpr (h.good.ne h.many (mem_avoids.mp r.misses).1)
  obtain ⟨a,l⟩ := h.main_data (k:=level lift Y.card)
  have g : Inputs lift b₀ n Y.card (ordinary F) (mainRows F (level lift Y.card)) a := by
    refine ⟨l,hlo,hlo',hhi,?_,?_,?_⟩
    · intro t i hi
      have pay := reach_pair hlo hlo' (by omega) t
      have hsub : mainRows F (level lift Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      have he := PairRay.DescentArm.all1319 pay h r hsub hk hw (by omega)
        (by omega : 0 < b₀.N) hlo' hM hi
      have ht := PairRay.DescentArm.twins1319 pay h r hsub hk hw (by omega)
        (by omega : 0 < b₀.N) hlo' hM (by omega : i-1 < Y.card)
      simp only [slotsPrice,price,ho,Bool.false_eq_true,ite_false,min_mul_of_nonneg _ _ (Nat.zero_le n)]
      exact le_min he (ht.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left hw' _))))
    · intro k H t Δ hi hH hk₀ ht ht' hk' hu
      have hdata : Data n (level lift k) (ordinary F) (mainRows F (level lift Y.card)) a :=
        { l with big := fun _ hs => (level_mono lift hi).trans (l.big hs) }
      have hsub : mainRows F (level lift Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact hcase.hit_count h r hsub hdata hi hH hk₀ hk hw (by omega)
        hlo hlo' hhi hM hr.2.2 hl ht ht' hk' hu
    exact fun _ hk' => PairRay.RankPrime.budget (by omega : 0 < b₀.N) hlo' hhi (hk'.trans hK) hp
  have hw := GramCheck.finish g tab ho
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
