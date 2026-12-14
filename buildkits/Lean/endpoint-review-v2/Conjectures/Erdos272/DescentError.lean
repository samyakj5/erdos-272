module

public import Conjectures.Erdos272.MillError

/-! A uniform error budget for n ≥ 1,000. -/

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
theorem descent_checks :
    prefixSum 1000 1017 1500 ≤ 23500000 ∧
    prefixSum 1018 1055 1500 ≤ 23923000 ∧
    prefixSum 1056 1154 1500 ≤ 24816000 ∧
    prefixSum 1155 1500 1500 ≤ 27142500 := by decide +kernel

theorem descent_band (hn : 1000 ≤ n) (hu : n ≤ 1500) :
    ∃ lo hi : ℕ, 0 < lo ∧ lo ≤ n ∧ (hi = 0 ∨ n ≤ hi) ∧
    prefixSum lo hi 1500 ≤ 23500*n := by
  obtain ⟨a,b,c,d⟩ := descent_checks
  by_cases h1 : n ≤ 1017
  · exact ⟨1000,1017,by decide,hn,.inr h1,a.trans (by omega)⟩
  by_cases h2 : n ≤ 1055
  · exact ⟨1018,1055,by decide,by omega,.inr h2,b.trans (by omega)⟩
  by_cases h3 : n ≤ 1154
  · exact ⟨1056,1154,by decide,by omega,.inr h3,c.trans (by omega)⟩
  exact ⟨1155,1500,by decide,by omega,.inr hu,d.trans (by omega)⟩

theorem harmonic1000 (hn : 1000 ≤ n) :
    (∑ d ∈ Icc 1 n, charge d * (n/d)) ≤ 235*n^2/10000 := by
  by_cases hn' : 1500 ≤ n
  · exact (harmonic1500 hn').trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by decide)))
  obtain ⟨lo,hi,hl,hn',hh,hc⟩ := descent_band hn (by omega)
  have hb : scale * (∑ d ∈ Icc 1 1500, charge d * (n/d)) ≤ 23500*n*n := by
    apply le_trans _ (Nat.mul_le_mul_right n hc)
    rw [prefix_eq,mul_sum,sum_mul]
    apply sum_le_sum
    intro d hd
    rw [mul_left_comm,mul_assoc]
    exact Nat.mul_le_mul (charge_tally _) (fee_bound (mem_Icc.mp hd).1 hl hn' hh)
  have hm : (∑ d ∈ Icc 1 n, charge d * (n/d)) ≤
      ∑ d ∈ Icc 1 1500, charge d * (n/d) :=
    sum_le_sum_of_subset (Icc_subset_Icc le_rfl (by omega))
  unfold scale at hb
  rw [mul_assoc,← sq] at hb
  omega

end RayErrors

theorem budget1000 (hn : 1000 ≤ n) :
    ErrorBudget n exceptionCost (235*n^2/10000) where
  ray := fun hf hx hy hn => exceptional hf hx hy hn
  point := fun _ hx => (line_cost hx).trans (RayErrors.harmonic1000 hn)

end PairRay

end
end Conjectures.Erdos272
