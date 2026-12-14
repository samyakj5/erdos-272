module

public import Conjectures.Erdos272.LagoonBlocks
public import Conjectures.Erdos272.CrestMoment
public import Conjectures.Erdos272.Channel317
public import Conjectures.Erdos272.ShoalWitness
public import Conjectures.Erdos272.SleetDiscount

/-! Bound point masses both by exposed pairs and by the cost of a second witness. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.SealLightPoint
open Holes WorstPoint PairRay.DescentArm
open scoped Classical
variable {n N M k K H t Δ u α β L : ℕ} {A F G : Family} {a x c v : ℤ} {B Y : Block}

def limit (N M k H t : ℕ) :=
  up ((k-2)*(H*(2*M+1+2*PairRay.Channel.base317 t)+2*PairRay.Channel.excess317 t-H^2)*unit) (N^2)

theorem limit_point (w : Witness F n c B) (r : Second F c v Y)
    (hg : G ⊆ F) (hx : x ∈ board n) (he : x ≠ c)
    (hG : ∀ S ∈ G, ¬ AP S) (ht : 2 ≤ t) (ht' : t ≤ 8)
    (hH : Y.card ≤ H) (hK : H ≤ N) (hN : 0 < N) (hn : N ≤ n) (hm : n ≤ M) (hb : n ≤ 317) :
    2*mass G (rowWeight k t) x*unit ≤ limit N M k H t*n^2 := by
  obtain ⟨T,hT,hx',hT'⟩ := r.rest x he
  have hsub := (through_sub G x).trans hg
  have hi := (PairRay.Channel.channel317 hb ht ht').hit (w.good.sub hsub) (w.inside.sub hsub)
    (W:=board n) (fun _ hs => w.inside (hsub hs)) Subset.rfl (star_through G x) hx
    hx' (fun _ hs => w.good.hits hT (hsub hs) (w.good.ne w.many hT))
    (hT'.trans hH) (by rw [card_board]; omega)
  rw [card_board] at hi
  have hw (S : Block) (hs : S ∈ through G x) : rowWeight k t S ≤ (k-2)*clipped t S := by
    have hv := through_sub G x hs
    have hf := card_pos.mpr (fringe_ne (w.good.ne w.many (hg hv)) (hG S hv))
    have hp : 1 ≤ clipped t S := by unfold clipped; omega
    unfold rowWeight
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hv := sum_le_sum hw
  rw [← mul_sum] at hv
  have hh : 2*massSum (through G x) t ≤ H*(2*M+1+2*PairRay.Channel.base317 t)+2*PairRay.Channel.excess317 t-H^2 := by
    apply Nat.le_sub_of_add_le
    exact hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  have hc : 2*mass G (rowWeight k t) x*unit ≤
      (k-2)*(H*(2*M+1+2*PairRay.Channel.base317 t)+2*PairRay.Channel.excess317 t-H^2)*unit := by
    apply Nat.mul_le_mul_right
    unfold mass massSum at *
    nlinarith only [hv,Nat.mul_le_mul_left (k-2) hh]
  exact hc.trans ((up_ge (by positivity : 0 < N^2)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)))

end ShortBound.SealLightPoint

namespace ShortBound.SealLightPoint
open scoped Classical
open WorstPoint WorstPoint.Gram GramCheck Holes
open Mid (Policy)
variable {m n K k H t Δ : ℕ} {F G A : Family} {B Y : Block} {c u a : ℤ}
variable {lift : Bool} {b : Policy}

open PairRay.DescentArm
def armPrice (lift : Bool) (b : Policy) (k H m t : ℕ) :=
  if lift then ((H-1)^2+m) * PairRay.Descent.scaled b.N (k-1) (PairRay.Channel.base317 t) (PairRay.Channel.excess317 t)
  else WorstPoint.Gram.slots H (m) * PairRay.Descent.scaled b.N (k-2)
    (PairRay.Channel.base317 t) (PairRay.Channel.excess317 t)

theorem give_support (hc : Case lift F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ n) (hj : 2*Y.card ≤ n)
    (hN : 150 ≤ b.N) (hn : b.N ≤ n) (hn' : n ≤ 317)
    (hv : B.card ≤ m) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    ∃ D : Block, D.card ≤ Y.card ∧ PairRay.Hit.totalHit D G t*unit ≤ armPrice lift b k H m t*n := by
  have hd := PairRay.Channel.rates317 hn' ht ht'

  cases lift with
  | false =>
    simp only [armPrice,Bool.false_eq_true,ite_false]
    change WorstPoint.Gram.Wide F n Y.card at hc
    obtain ⟨D,hD,he⟩ := hc.lagoonSupport h r hd hg (by omega) hl (by omega) hj (by omega : 0 < b.N)
      hn (by omega : 0 < k-2) (by omega)
    exact ⟨D,hD,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (slots_mono hH hv)))⟩
  | true =>
    simp only [armPrice,ite_true]
    obtain ⟨D,hD,he⟩ := PairRay.Hit.lagoonTwin hd h r hg hl hw hj (by omega : 0 < b.N)
      hn (by omega : 0 < k-1) (by omega)
    have hu : twinSlots Y.card B.card ≤ (H-1)^2+m :=
      Nat.add_le_add (Nat.pow_le_pow_left (Nat.sub_le_sub_right hH _) _) hv
    exact ⟨D,hD,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu))⟩




end ShortBound.SealLightPoint

end
end Conjectures.Erdos272
