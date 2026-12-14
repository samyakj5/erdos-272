module

public import Conjectures.Erdos272.ReduceSecond

/-! Linear exception and regular estimates for the middle range. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace PairRay
open RayErrors

theorem linear_prefix (hn : n ≤ 5000) :
    scale * (∑ d ∈ Icc 1 n, charge d * (n/d)) ≤ 34750000*n := by
  have h₁ : prefixSum 1 0 5000 = prefixSum 6500 0 5000 := by
    rw [prefix_eq,prefix_eq]
    simp only [fee,ite_true]
  have hc := h₁.trans_le closed_checks.2.2.2.2
  have hb : scale * (∑ d ∈ Icc 1 5000, charge d * (n/d)) ≤ 34750000*n := by
    apply le_trans _ (Nat.mul_le_mul_right n hc)
    rw [prefix_eq,mul_sum,sum_mul]
    apply sum_le_sum
    intro d hd
    rw [mul_left_comm,mul_assoc]
    have hp := (mem_Icc.mp hd).1
    by_cases h0 : n = 0
    · simp [h0]
    exact Nat.mul_le_mul (charge_tally _) (fee_bound hp (by decide)
        (Nat.pos_of_ne_zero h0) (.inl rfl))
  exact (Nat.mul_le_mul_left scale (sum_le_sum_of_subset (Icc_subset_Icc le_rfl hn))).trans hb

theorem linear_budget (hn : n ≤ 5000) {u : ℕ} (hp : 34750000 ≤ u*n) :
    ∃ C τ, ErrorBudget n C τ ∧ τ*ShortBound.unit ≤ u*n^2 := by
  refine ⟨exceptionCost, ∑ d ∈ Icc 1 n, charge d * (n/d),?_,?_⟩
  · exact ⟨fun hf hx hy hne => exceptional hf hx hy hne,fun _ hx => line_cost hx⟩
  rw [mul_comm _ ShortBound.unit]
  exact (linear_prefix hn).trans (by simpa only [mul_assoc,sq] using Nat.mul_le_mul_right n hp)

end PairRay
namespace RegularEstimate

theorem three_aux (hf : Good F) (hb : Inside (m+1) F) (hm : 2999 ≤ m) :
    4000 * (regular F).card + 1000 * Holes.deficit (m+1) (byStep (regular F) 1) ≤
      1654*(m+1)^2 := by
  have hu : Icc 1 (m/2) = Icc 1 1000 ∪ Ioc 1000 (m/2) := by ext; simp; omega
  have hd : Disjoint (Icc 1 1000) (Ioc 1000 (m/2)) := by
    rw [disjoint_left]
    intro j hj hk
    exact (not_lt_of_ge (mem_Icc.mp hj).2) (mem_Ioc.mp hk).1
  rw [truncate hf hb,hu,sum_union hd]
  have hs := mid_head hf hb (by omega)
  have ht := tail_count hf hb (by omega : 1000 ≤ m/2)
  have ht' := Nat.div_mul_le_self (m^2) 1000
  have hm' : 2*m ≤ m^2/(m/2) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < m/2)]
    have hw : 2*(m/2) ≤ m := Nat.mul_div_le m 2
    nlinarith only [Nat.mul_le_mul_left m hw]
  have bound : 3291*m^2+54000*m ≤ 3308*(m+1)^2+15976000 := by
    have hx := Nat.mul_le_mul hm hm
    nlinarith only [hm,hx,Nat.mul_le_mul_left m hm]
  omega


end RegularEstimate

theorem regular3000 (hf : Good F) (hb : Inside n F) (hn : 3000 ≤ n) :
    4000 * (regular F).card + 1000 * Holes.deficit n (byStep (regular F) 1) ≤ 1654*n^2 := by
  cases n with
  | zero => omega
  | succ m => exact RegularEstimate.three_aux hf hb (by omega)

end
end Conjectures.Erdos272
