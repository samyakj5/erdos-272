module

public import Conjectures.Erdos272.RayErrors

/-! A total ray error allowance of 1.3% on the shorter boards. -/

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
theorem mid_checks :
    prefixSum 2200 2300 5000 ≤ 28600000 ∧
    prefixSum 2300 2450 5000 ≤ 29900000 ∧
    prefixSum 2450 2680 5000 ≤ 31850000 := by decide +kernel

theorem mid_band (hn : 2200 ≤ n) :
    ∃ lo hi : ℕ, 0 < lo ∧ lo ≤ n ∧ (hi = 0 ∨ n ≤ hi) ∧
    prefixSum lo hi 5000 ≤ 13000*n := by
  obtain ⟨a,b,c⟩ := mid_checks
  by_cases h1 : n ≤ 2300
  · exact ⟨2200,2300,by decide,hn,.inr h1,a.trans (by omega)⟩
  by_cases h2 : n ≤ 2450
  · exact ⟨2300,2450,by decide,by omega,.inr h2,b.trans (by omega)⟩
  by_cases h3 : n ≤ 2680
  · exact ⟨2450,2680,by decide,by omega,.inr h3,c.trans (by omega)⟩
  refine ⟨2680,0,by decide,by omega,.inl rfl,?_⟩
  have h : prefixSum 2680 0 5000 = prefixSum 6500 0 5000 := by
    rw [prefix_eq,prefix_eq]
    simp only [fee,ite_true]
  rw [h]
  exact closed_checks.2.2.2.2.trans (by omega)

theorem harmonic2200 (hn : 2200 ≤ n) :
    (∑ d ∈ Icc 1 n, charge d * (n/d)) ≤ 130*n^2/10000 := by
  by_cases hn' : 5000 ≤ n
  · exact (harmonic hn').trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by decide)))
  obtain ⟨lo,hi,hl,hn',hh,hc⟩ := mid_band hn
  have hb : scale * (∑ d ∈ Icc 1 5000, charge d * (n/d)) ≤ 13000*n*n := by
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

theorem budget2200 (hn : 2200 ≤ n) :
    ErrorBudget n exceptionCost (130*n^2/10000) where
  ray := fun hf hx hy hn => exceptional hf hx hy hn
  point := fun _ hx => (line_cost hx).trans (RayErrors.harmonic2200 hn)

end PairRay

end
end Conjectures.Erdos272
