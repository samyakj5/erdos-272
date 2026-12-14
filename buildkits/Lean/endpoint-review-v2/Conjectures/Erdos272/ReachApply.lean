module

public import Conjectures.Erdos272.ReachBudget
public import Conjectures.Erdos272.ReachReg

/-! Apply the multiplicity bounds to a family without a common point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open ShortBound Holes
namespace WorstPoint
open ShortBound.Mid (Policy slots)
open ShortBound.Reach
variable {a c u : ℤ} {Y : Block} {b₀ : Policy}

theorem Second.reach_lone (h : Witness F n c B) (r : Second F c u Y) (hn : 1000 ≤ n)
    (hu : n ≤ 1499) (hk : 2*Y.card < B.card) (hs : 1000*B.card ≤ 49*n)
    (tab : Table b₀ 2 (3*b₀.M/50)) (ho : b₀.lone = true) (hlo : 150 ≤ b₀.N)
    (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M) (hp : reachToll b₀)
    (hc : b₀.cap = 81400) : F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := h.data
  have g : Inputs b₀ n B.card (ordinary F) (gaps F c) a := by
    refine ⟨l,hlo,hlo',hhi,?_,?_⟩
    · intro t i hi
      have pay := reach_pair hlo hlo' (by omega) t
      have hsub : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
      have he := PairRay.Descent.rest1499 pay h r hsub
        (fun _ hs => (mem_avoids.mp (mem_crooked.mp hs).1).2) (by omega)
        (by omega : Y.card-1 ≤ B.card/2) (by omega) (by omega : 0 < b₀.N)
        hlo' hu (show i / 2 ≤ B.card / 2 by omega)
      simpa only [slots,price,ho,ite_true] using he
    exact PairRay.Descent.budget hlo' hhi hp
  have hw := lone_finish g tab (by omega) h.two (by omega)
  rw [hc,ite_eq_left ho] at hw
  have ha := h.regular1000 hn hu
  have hd := h.divide
  have ht := h.tiny_small
  have hr := h.rooted_bound
  have he := sq_base n
  unfold unit at hw
  have h₃ := Nat.mul_le_mul_right n hn
  rw [← sq] at h₃
  unfold szabo
  omega

theorem Second.reach_tight (h : Witness F n c B) (r : Second F c u Y) (hn : 1000 ≤ n)
    (hM : n ≤ 1499) (hk : Y.card ≤ B.card) (hl : B.card ≤ 2*Y.card)
    (tab : ∃ k H, k ≤ Y.card ∧ Y.card ≤ H ∧ Reach.Covers b₀ k H)
    (ho : b₀.lone = false) (hlo : 150 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : reachToll b₀)
    (hs : 1000*B.card ≤ 49*n)
    (hc : b₀.cap = 81400 ∨ ∃ P k, 3 ≤ k ∧ k ≤ Y.card ∧
       checkGains k P b₀.N (b₀.M+1-b₀.N) = true ∧ 4*b₀.cap*b₀.M+5200000 ≤ 344000*b₀.M+P*1000 ∧
       86000 ≤ b₀.cap) :
    F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := h.main_data (k:=Y.card)
  have g : Inputs b₀ n Y.card (ordinary F) (mainRows F Y.card) a := by
    refine ⟨l,hlo,hlo',hhi,?_,?_⟩
    · intro t i hi
      have pay := reach_pair hlo hlo' (by omega) t
      have he := PairRay.Descent.all1499 pay h r (G:=mainRows F Y.card)
        ((filter_subset ..).trans (filter_subset ..)) hk hl (by omega) (by omega : 0 < b₀.N) hlo' hM hi
      simpa only [slots,price,ho,Bool.false_eq_true,ite_false,mul_assoc] using he
    exact PairRay.Descent.budget hlo' hhi hp
  have hw := Reach.finish g tab ho
  have hd := r.short h hk
  have he := sq_base n
  unfold unit at hw
  unfold szabo
  rcases hc with hc | ⟨P,k,h₃,h₄,h₅,h₆,h₇⟩
  · have ht := h.tiny_small
    have ha : 4000*(regular F).card+1000*deficit n (ordinary F) ≤ 1664*n^2 := h.regular1000 hn hM
    have h₃ := Nat.mul_le_mul_right n hn
    rw [← sq] at h₃
    rw [hc] at hw
    by_cases hy : 2 < B.card
    · have hey := h.tiny_large hy
      omega
    have hf' : F ⊆ tiny F ∪ regular F ∪ mainRows F Y.card := by
      intro S hs
      by_cases hu : S.card ≤ 2
      · exact mem_union_left _ (mem_union_left _ (mem_tiny.mpr ⟨hs,hu⟩))
      by_cases hp : AP S
      · exact mem_union_left _ (mem_union_right _ (mem_regular.mpr ⟨hs,hp,by omega⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_crooked.mpr ⟨hs,hp⟩,by omega⟩)
    have he' := (card_le_card hf').trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
    omega
  have ht := h.tiny_large (by omega)
  have ha := r.regular_gain h h₅ hlo' (by omega) (by omega) h₄ hk
  have hc : 4*b₀.cap*n + 5200000 ≤ 344000*n + P*1000 := by
    nlinarith only [h₆,Nat.mul_le_mul h₇ hhi,hhi,h₇,Nat.mul_le_mul_left b₀.cap hhi,
      Nat.mul_le_mul_left (b₀.M-n) h₇,Nat.sub_add_cancel hhi,congrArg (fun x => b₀.cap*x) (Nat.sub_add_cancel hhi)]
  have hq := Nat.mul_le_mul_right n hc
  rw [add_mul,add_mul,mul_assoc (4*b₀.cap),mul_assoc 344000,← sq,mul_right_comm P] at hq
  omega


end WorstPoint

end
end Conjectures.Erdos272

