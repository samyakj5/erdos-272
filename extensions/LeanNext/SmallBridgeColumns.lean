module

public import LeanNext.SmallBridgeRows
public import LeanNext.SevenBridgeRates

/-! Transfer the repeated-label price to the strict second witness,
keeping the ordinary deficit in the calculation. The parameter b
is the extra charge on the ordinary grid. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeColumns
open Finset WorstPoint Holes CoverGraph
open SevenBridge (scale rate signed overhead)
open SmallHeight (secondPrice)
open scoped Classical
noncomputable section

variable {F : Family} {n A L T P R E N b M D : ℕ} {B Y : Block} {c u : ℤ}

theorem away (w : Witness F n c B) (r : Second F c u Y)
    (lt : Y.card < B.card) (room : 2*Y.card ≤ n) (hi : n ≤ 368) (lo : 6 ≤ B.card)
    (pass : signed n B.card = true) :
    scale n*(4*(gaps F c).card) ≤
      scale n*(2*secondPrice n (Y.card-1) + overhead n B.card (Y.card-1)) +
        rate n B.card * deficit n (ordinary F) := by
  have sub : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
  have miss (S : Block) (hs : S ∈ gaps F c) : c ∉ S :=
    (mem_avoids.mp (mem_crooked.mp hs).1).2
  have hc : c ∈ Y := by
    by_contra no
    exact lt.not_ge (w.lower _ (mem_avoids.mpr ⟨(mem_avoids.mp r.misses).1,no⟩))
  have size : (Y.erase c).card ≤ Y.card-1 := (card_erase_of_mem hc).le
  obtain ⟨a,data⟩ := w.data
  have bill := SevenBridge.clip data size lo pass
  have hd := PairRay.Channel.rates hi (by decide : 2 ≤ 2) (by decide)
  have cost := PairRay.Ridge.rest hd w r sub miss lt le_rfl (by omega)
  have bound : PairRay.Hit.totalHit (Y.erase c) (gaps F c) 2 ≤ secondPrice n (Y.card-1) := by
    change PairRay.Hit.totalHit (Y.erase c) (gaps F c) 2 + (Y.card-1)^3 ≤
      (Y.card-1)*((Y.card-1)*(n+3)+24) at cost
    unfold secondPrice
    omega
  exact bill.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)) _)

def paid (A L T P R E N b : ℕ) :=
  let t := A-L
  decide (0 < L ∧ L ≤ A ∧ ((115+b)*L+b*t)*P + (115+b)*A*T+t*E ≤
    ((115+b)*L+b*t)*R+t*N)

set_option maxHeartbeats 3000000 in
theorem paid_sound (need : N ≤ E+460*M+b*D)
    (weight : A*(4*M) ≤ A*T+L*D) (pass : paid A L T P R E N b = true) :
    P+4*M ≤ R+D := by
  let t := A-L
  have ok : 0 < L ∧ L ≤ A ∧ ((115+b)*L+b*t)*P + (115+b)*A*T+t*E ≤
      ((115+b)*L+b*t)*R+t*N := of_decide_eq_true pass
  obtain ⟨pos,slope,final⟩ := ok
  by_contra! bad
  have eq : L+t = A := Nat.add_sub_of_le slope
  have charge := Nat.mul_le_mul_left (115+b) weight
  have high := Nat.mul_le_mul_left t need
  have pt : 0 < (115+b)*L+b*t := by positivity
  have fail := Nat.mul_lt_mul_of_pos_left bad pt
  linarith only [charge,high,fail,final,congrArg (fun i => (115+b)*i*M) eq]

end
end Conjectures.Erdos272.Middle.SmallBridgeColumns
