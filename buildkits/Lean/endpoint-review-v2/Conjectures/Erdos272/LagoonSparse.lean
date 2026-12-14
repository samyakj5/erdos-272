module

public import Conjectures.Erdos272.LagoonOne

/-! An unweighted ceiling for sparse short rows. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.LagoonCheck
open Holes WorstPoint
open Mid (Policy)
open HitCheck (room reserveRoot)
open scoped Classical
variable {n k H h q Δ : ℕ} {b : Policy} {G A : Family} {a : ℤ}

def SparseTop (b : Policy) (k H : ℕ) :=
  ∃ Δ, ((H-1)^2+b.ep)*unit ≤ (b.cap+Δ)*b.N ∧ ChainAt true b k H Δ 0 unit

theorem sparse_finish (l : Inputs true b n h q A G a) (ht : ∃ k H, k ≤ h ∧ h ≤ H ∧ SparseTop b k H)
    (ho : b.lone = false) (hh : G.card*unit ≤ ((h-1)^2+b.ep)*unit*n) :
    4*G.card*unit ≤ 4*b.cap*n^2 + deficit n A*unit+q*unit := by
  obtain ⟨k,H,hk,hH,Δ,hu,hr⟩ := ht
  by_cases he : deficit n A*unit ≤ 4*Δ*n^2
  · have hb : Pine.Band n A 0 unit := by
      refine ⟨by simp,?_⟩
      have he : (exterior n A).card ≤ n := by have := l.atlas.cut; omega
      exact (Nat.mul_le_mul_right _ he).trans_eq (mul_comm ..)
    obtain ⟨j,hj,hj'⟩ := hr l hk hH hb he
    simp only [room,reserveRoot,ho,Bool.false_eq_true,ite_false,Nat.sub_zero] at hj
    nlinarith only [hj,hj']
  have hw := hh.trans (Nat.mul_le_mul_right n
    ((Nat.mul_le_mul_right unit (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.sub_le_sub_right hH 1) 2) b.ep)).trans
      (hu.trans (Nat.mul_le_mul_left _ l.boardLo))))
  nlinarith only [he,hw,Nat.zero_le (q*unit)]

end ShortBound.LagoonCheck


open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open ShortBound Holes
namespace WorstPoint
open ShortBound.Mid (Policy)
open ShortBound.GramCheck (level level_mono hitPrice)
open ShortBound.LagoonCheck
open ShortBound.HitCheck (price slotsPrice)
variable {K : ℕ} {a c u : ℤ} {Y : Block} {b₀ : Policy}



theorem Second.lagoon_sparse (h : Witness F n c B) (r : Second F c u Y) (hcase : Gram.Case true F n Y.card)
    (hproof : LagoonShift.Support true F Y.card 1)
    (hn : 150 ≤ n) (hN : 300 ≤ b₀.N)
    (hM : n ≤ 368) (hk : Y.card ≤ B.card) (hl : B.card ≤ b₀.ep)
    (tab : ∃ k H, k ≤ Y.card ∧ Y.card ≤ H ∧ LagoonCheck.SparseTop b₀ k H)
    (ho : b₀.lone = false) (hlo : 150 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : crestToll b₀ K) (hK : level true Y.card+b₀.high ≤ K)
    (hup : b₀.high=0 ∨ level true Y.card+b₀.high ≤ B.card)
    (hs : Y.card ≤ 43)
    (hc : ∃ P k, 4 ≤ k ∧ k ≤ Y.card ∧
       Gram.checkGain true k P b₀.N (b₀.M+1-b₀.N) = true ∧ 4*b₀.cap*b₀.M+5050000 ≤ 344000*b₀.M+P*1000 ∧
       4*b₀.cap*b₀.N+5050000 ≤ 344000*b₀.N+P*1000) :
    F.card ≤ szabo n := by
  obtain ⟨P,k,h₃,h₄,h₅,h₆,h₇⟩ := hc
  have hw : B.card ≤ n := (card_le_card (h.inside (mem_avoids.mp h.misses).1)).trans_eq (card_board n)
  obtain ⟨a,l⟩ := h.main_data (k:=level true Y.card)
  have g : Inputs true b₀ n Y.card (Tidal.fee F n (level true k)) (ordinary F) (mainRows F (level true Y.card)) a := by
    refine ⟨l,?_,hlo,hlo',hhi,?_,?_,hN,?_,?_⟩
    · have hG : mainRows F (level true Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      have ha : ordinary F ⊆ F := step_sub Subset.rfl _
      exact Tidal.access h (by omega) hG ha (by unfold level; split <;> omega) (by unfold level; split <;> omega) (by omega)
    · refine ⟨c,h.point,?_⟩
      intro S hS hs
      rcases hup with he|he
      · rw [he,add_zero]
        exact l.big hS
      have hsub : mainRows F (level true Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact he.trans (h.lower S (mem_avoids.mpr ⟨hsub hS,hs⟩))
    · exact fun _ hk' => PairRay.CrestPrime.budget (by omega : 0 < b₀.N) hlo' hhi (hk'.trans hK) hp
    · intro k H t hH hK ht ht'
      have hsub : mainRows F (level true Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact ⟨c,fun _ hx he => ShortBound.Lagoon.limit_point h r hsub hx he
        (fun _ hs => l.crooked hs) ht ht' hH hK (by omega) hlo' hhi hM⟩
    · intro k H t Δ α β σ i v hR hband hi hH hk₀ hk₆ ht ht' hk' hu hgate
      have hdata : Data n (level true k) (ordinary F) (mainRows F (level true Y.card)) a :=
        { l with big := fun _ hs => (level_mono true hi).trans (l.big hs) }
      have hsub : mainRows F (level true Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      by_cases hm : B.card ≤ Lagoon.cut b₀ i
      · left
        exact ShortBound.Lagoon.gram_count hR hN hband hcase h r hsub hdata hi hH hk₀ hk₆ hk hw (by omega)
          hlo hlo' hhi hM hm ht ht' hk' hu
      right
      exact LagoonShift.above_bound hproof (by decide) hR hband h r hsub hdata hu hN hlo' hhi hM hl hk₆ hi hH hgate (lt_of_not_ge hm)
  have hsub : mainRows F (level true Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
  obtain ⟨D,_,he⟩ := PairRay.Hit.lagoonTwin (PairRay.Ridge.single n) h r hsub hk hw
    (by omega) (by decide : 0 < (1:ℕ)) (by omega) (by decide : 0 < (1:ℕ)) (by omega)
  let G := mainRows F (level true Y.card)
  have hi : G.card ≤ PairRay.Hit.totalHit D G 1 := by
    have hu := sum_le_sum (s:=G) (fun S hS => (show 1 ≤ PairRay.Hit.raised D 1 S by
      unfold PairRay.Hit.raised
      split
      · exact le_min le_rfl (card_pos.mpr (fringe_ne (h.good.ne h.many (hsub hS)) (l.crooked hS)))
      exact le_rfl))
    simpa only [PairRay.Hit.totalHit,sum_const,smul_eq_mul,mul_one] using hu
  have ht : G.card*unit ≤ ((Y.card-1)^2+B.card)*unit*n := (Nat.mul_le_mul_right _ hi).trans he
  have hw := LagoonCheck.sparse_finish g tab ho (ht.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left hl _))))
  have he := sq_base n
  unfold unit at hw
  unfold szabo
  have ha := Tidal.gain h r hcase hk (by omega) (by omega) h₃ h₄ h₅ hlo' (by omega)
  have hc : 4*b₀.cap*n + 5050000 ≤ 344000*n + P*1000 := by
    by_cases hb : 344000 ≤ 4*b₀.cap
    · nlinarith only [h₆,Nat.mul_le_mul_left (4*b₀.cap-344000) hhi,
        congrArg (fun x => x*n) (Nat.sub_add_cancel hb),congrArg (fun x => x*b₀.M) (Nat.sub_add_cancel hb)]
    have hb' : 4*b₀.cap ≤ 344000 := by omega
    nlinarith only [h₇,Nat.mul_le_mul_left (344000-4*b₀.cap) hlo',
      congrArg (fun x => x*n) (Nat.sub_add_cancel hb'),congrArg (fun x => x*b₀.N) (Nat.sub_add_cancel hb')]
  have hq := Nat.mul_le_mul_right n hc
  rw [add_mul,add_mul,mul_assoc (4*b₀.cap),mul_assoc 344000,← sq,mul_right_comm P] at hq
  omega

end WorstPoint
namespace ShortBound.LagoonCheck
open WorstPoint
variable {k H N M u p P R δ : ℕ}
theorem sparse_of (hv : SparseTop ⟨N,M,(H+R),δ,p,u,false⟩ k H)
    (hp : crestToll ⟨N,M,(H+R),δ,p,u,false⟩ (ShortBound.GramCheck.level true H+δ))
    (hg : Gram.checkGain true k P N (M+1-N) = true)
    (hc : 4*u*M+5050000 ≤ 344000*M+P*1000 ∧ 4*u*N+5050000 ≤ 344000*N+P*1000)
    (hj : 4 ≤ k ∧ 300 ≤ N ∧ M ≤ 368) : Section true R δ N M k H := by
  intro n F c x B Y h r hcase hproof hk hs hub hup hlo hhi hy hY
  exact r.lagoon_sparse (b₀:=⟨N,M,(H+R),δ,p,u,false⟩) h hcase hproof (by omega) hj.2.1 (by omega) hk (show B.card ≤ (H+R) by omega)
    ⟨k,H,hy,hY,hv⟩ rfl (show 150 ≤ N by omega) hlo hhi hp (Nat.add_le_add_right (GramCheck.level_mono true hY) _) hup hs
    ⟨P,k,hj.1,hy,hg,hc⟩

end ShortBound.LagoonCheck

end
end Conjectures.Erdos272
