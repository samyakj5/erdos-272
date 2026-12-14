module

public import Conjectures.Erdos272.ReduceErrors

/-! Point costs for boards of size 2,000 through 2,199. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace PairRay
namespace RayErrors

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem narrow_checks :
    prefixSum 2000 2100 5000 ≤ 27800000 ∧
    prefixSum 2100 2199 5000 ≤ 29190000 := by decide +kernel

theorem harmonic2000 (hn : 2000 ≤ n) (hu : n ≤ 2199) :
    (∑ d ∈ Icc 1 n, charge d * (n/d)) ≤ 139*n^2/10000 := by
  have hs : ∃ lo hi : ℕ, 0 < lo ∧ lo ≤ n ∧ (hi = 0 ∨ n ≤ hi) ∧
      prefixSum lo hi 5000 ≤ 13900*n := by
    obtain ⟨a,b⟩ := narrow_checks
    by_cases h : n ≤ 2100
    · exact ⟨2000,2100,by decide,hn,.inr h,a.trans (by omega)⟩
    exact ⟨2100,2199,by decide,by omega,.inr hu,b.trans (by omega)⟩
  obtain ⟨lo,hi,hl,hn',hh,hc⟩ := hs
  have hb : scale * (∑ d ∈ Icc 1 5000, charge d * (n/d)) ≤ 13900*n*n := by
    apply le_trans _ (Nat.mul_le_mul_right n hc)
    rw [prefix_eq,mul_sum,sum_mul]
    apply sum_le_sum
    intro d hd
    rw [mul_left_comm,mul_assoc]
    exact Nat.mul_le_mul (charge_tally _) (fee_bound (mem_Icc.mp hd).1 hl hn' hh)
  have hm : (∑ d ∈ Icc 1 n, charge d * (n/d)) ≤
      ∑ d ∈ Icc 1 5000, charge d * (n/d) :=
    sum_le_sum_of_subset (Icc_subset_Icc le_rfl (by omega))
  unfold scale at hb
  rw [mul_assoc,← sq] at hb
  omega

end RayErrors

theorem budget2000 (hn : 2000 ≤ n) (hu : n ≤ 2199) :
    ErrorBudget n exceptionCost (139*n^2/10000) where
  ray := fun hf hx hy hn => exceptional hf hx hy hn
  point := fun _ hx => (line_cost hx).trans (RayErrors.harmonic2000 hn hu)

end PairRay

end
end Conjectures.Erdos272
