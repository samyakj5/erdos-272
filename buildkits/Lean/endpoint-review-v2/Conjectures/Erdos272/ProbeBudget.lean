module

public import Conjectures.Erdos272.ProbeReg
public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceApply

/-! The exact pair charge at each fringe threshold and a kernel-checked harmonic bound. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace WorstPoint

open ShortBound ShortBound.Probe PairRay.RayErrors
open ShortBound.Mid (Policy)

theorem probe_pair {b : Policy} (hl : 1500 ≤ b.N) (hn : b.N ≤ n) (hu : n ≤ 1759) (t : ℕ) :
    PairCharge n t (Probe.fee b t) := by
  have hcost (m : ℕ) : m*unit ≤ up (m*unit) b.N*n :=
    (up_ge (by omega)).trans (Nat.mul_le_mul_left _ hn)
  unfold Probe.fee
  split
  next ht =>
    intro G x y hf hb hx hy hne
    have hm := PairRay.SharpClip.total1999 (n:=n) (by omega) ht hf hb hx hy hne
    nlinarith only [Nat.mul_le_mul_right unit hm,
      Nat.mul_le_mul_left t (hcost (PairRay.SharpClip.rate t))]
  exact weak_pair (by omega) (hcost 345)

def toll (b : Policy) : Prop :=
  prefixSum b.N b.M 1759 ≤ b.pt*b.N

theorem probe_budget {b : Policy} (hl : 1500 ≤ b.N) (hn : b.N ≤ n) (hh : n ≤ b.M)
    (hu : n ≤ 1759) (hc : toll b) :
    ∃ C τ, ErrorBudget n C τ ∧ τ*unit ≤ b.pt*n^2 := by
  let τ := ∑ d ∈ Icc 1 n, charge d * (n/d)
  have he : ErrorBudget n PairRay.exceptionCost τ :=
    ⟨fun hf hx hy hn => PairRay.exceptional hf hx hy hn, fun _ hx => PairRay.line_cost hx⟩
  refine ⟨_,_,he,?_⟩
  have h₁ : scale * (∑ d ∈ Icc 1 1759, charge d * (n/d)) ≤ (b.pt*b.N)*n := by
    apply le_trans _ (Nat.mul_le_mul_right n hc)
    rw [prefix_eq,mul_sum,sum_mul]
    apply sum_le_sum
    intro d hd
    rw [mul_left_comm,mul_assoc]
    exact Nat.mul_le_mul (charge_tally _) (fee_bound (mem_Icc.mp hd).1 (by omega) hn (.inr hh))
  have h₂ : τ ≤ ∑ d ∈ Icc 1 1759, charge d * (n/d) :=
    sum_le_sum_of_subset (Icc_subset_Icc le_rfl hu)
  rw [mul_comm]
  apply ((Nat.mul_le_mul_left scale h₂).trans h₁).trans
  rw [mul_assoc,sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)

end WorstPoint
end
end Conjectures.Erdos272

