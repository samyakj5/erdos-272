module

public import Conjectures.Erdos272.ReduceErrors

/-! Total price at a point on 1,800 through 1,999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace PairRay
namespace RayErrors

set_option maxRecDepth 31800 in
set_option maxHeartbeats 8000000 in
theorem lite_checks :
    prefixSum 1800 1850 5000 ≤ 27000000 ∧
    prefixSum 1850 1920 5000 ≤ 27750000 ∧
    prefixSum 1920 1999 5000 ≤ 28800000 := by decide +kernel

theorem harmonic1800 (hn : 1800 ≤ n) (hu : n ≤ 1999) :
    (∑ d ∈ Icc 1 n, charge d * (n/d)) ≤ 150*n^2/10000 := by
  have hs : ∃ lo hi : ℕ, 0 < lo ∧ lo ≤ n ∧ (hi = 0 ∨ n ≤ hi) ∧
      prefixSum lo hi 5000 ≤ 15000*n := by
    obtain ⟨a,b,c⟩ := lite_checks
    by_cases h : n ≤ 1850
    · exact ⟨1800,1850,by decide,hn,.inr h,a.trans (by omega)⟩
    by_cases h' : n ≤ 1920
    · exact ⟨1850,1920,by decide,by omega,.inr h',b.trans (by omega)⟩
    exact ⟨1920,1999,by decide,by omega,.inr hu,c.trans (by omega)⟩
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

theorem budget1800 (hn : 1800 ≤ n) (hu : n ≤ 1999) :
    ErrorBudget n exceptionCost (150*n^2/10000) where
  ray := fun hf hx hy hn => exceptional hf hx hy hn
  point := fun _ hx => (line_cost hx).trans (RayErrors.harmonic1800 hn hu)

end PairRay

end
end Conjectures.Erdos272
