module

public import Conjectures.Erdos272.LagoonBlocks
public import Conjectures.Erdos272.CrestMoment
public import Conjectures.Erdos272.SleetDiscount

/-! Bound point masses both by exposed pairs and by the cost of a second witness. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Lagoon
open Holes WorstPoint PairRay.DescentArm
open scoped Classical
variable {n N M k K H t Δ u α β L : ℕ} {A F G : Family} {a x c v : ℤ} {B Y : Block}

def limit (N M k H t : ℕ) :=
  up ((k-2)*(H*(2*M+1+2*PairRay.Channel.channelBase t)+2*PairRay.Channel.channelExcess t-H^2)*unit) (N^2)

theorem limit_point (w : Witness F n c B) (r : Second F c v Y)
    (hg : G ⊆ F) (hx : x ∈ board n) (he : x ≠ c)
    (hG : ∀ S ∈ G, ¬ AP S) (ht : 2 ≤ t) (ht' : t ≤ 8)
    (hH : Y.card ≤ H) (hK : H ≤ N) (hN : 0 < N) (hn : N ≤ n) (hm : n ≤ M) (hb : n ≤ 368) :
    2*mass G (rowWeight k t) x*unit ≤ limit N M k H t*n^2 := by
  obtain ⟨T,hT,hx',hT'⟩ := r.rest x he
  have hsub := (through_sub G x).trans hg
  have hi := (PairRay.Channel.channel368 hb ht ht').hit (w.good.sub hsub) (w.inside.sub hsub)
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
  have hh : 2*massSum (through G x) t ≤ H*(2*M+1+2*PairRay.Channel.channelBase t)+2*PairRay.Channel.channelExcess t-H^2 := by
    apply Nat.le_sub_of_add_le
    exact hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  have hc : 2*mass G (rowWeight k t) x*unit ≤
      (k-2)*(H*(2*M+1+2*PairRay.Channel.channelBase t)+2*PairRay.Channel.channelExcess t-H^2)*unit := by
    apply Nat.mul_le_mul_right
    unfold mass massSum at *
    nlinarith only [hv,Nat.mul_le_mul_left (k-2) hh]
  exact hc.trans ((up_ge (by positivity : 0 < N^2)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)))

end ShortBound.Lagoon

end
end Conjectures.Erdos272
