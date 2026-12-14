module

public import Conjectures.Erdos272.ReduceErrors

/-! Total price at a point on 1,760 through 1,799 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace PairRay
namespace RayErrors

set_option maxRecDepth 31760 in
set_option maxHeartbeats 8000000 in
theorem fine_checks :
    prefixSum 1760 1769 5000 ≤ 26400000 ∧
    prefixSum 1769 1770 5000 ≤ 26535000 ∧
    prefixSum 1770 1799 5000 ≤ 26550000 := by decide +kernel

theorem harmonic1760 (hn : 1760 ≤ n) (hu : n ≤ 1799) :
    (∑ d ∈ Icc 1 n, charge d * (n/d)) ≤ 150*n^2/10000 := by
  have hs : ∃ lo hi : ℕ, 0 < lo ∧ lo ≤ n ∧ (hi = 0 ∨ n ≤ hi) ∧
      prefixSum lo hi 5000 ≤ 15000*n := by
    obtain ⟨a,b,c⟩ := fine_checks
    by_cases h : n ≤ 1769
    · exact ⟨1760,1769,by decide,hn,.inr h,a.trans (by omega)⟩
    by_cases h' : n ≤ 1770
    · exact ⟨1769,1770,by decide,by omega,.inr h',b.trans (by omega)⟩
    exact ⟨1770,1799,by decide,by omega,.inr hu,c.trans (by omega)⟩
  obtain ⟨lo,hi,hl,hn',hh,hc⟩ := hs
  have hb : scale * (∑ d ∈ Icc 1 5000, charge d * (n/d)) ≤ 15000*n*n := by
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

theorem budget1760 (hn : 1760 ≤ n) (hu : n ≤ 1799) :
    ErrorBudget n exceptionCost (150*n^2/10000) where
  ray := fun hf hx hy hn => exceptional hf hx hy hn
  point := fun _ hx => (line_cost hx).trans (RayErrors.harmonic1760 hn hu)

end PairRay

end
end Conjectures.Erdos272
