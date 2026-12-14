module

public import Conjectures.Erdos272.ReserveGridRates

/-! Width estimates for rooted grids. The finite sieve consists only of inequalities in natural numbers. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid
open scoped Classical

variable {n d k l r w : ℕ} {U : Pool}


def pureFee (w : ℕ) : ℕ :=
  if w < 3 then 1 else if w < 4 then 3 else if w < 8 then 26 else if w < 12 then 42 else 66

theorem pure_table : ∀ w ∈ range 140, 31 ≤ w →
    21*(w*w/4+w) + 20*(∑ a ∈ sieve w, (w/a).choose 2) ≤
      20*w.choose 2 + 42 + pureFee w := by
  set_option maxHeartbeats 5000000 in
    set_option maxRecDepth 6000 in decide +kernel

theorem pure_small_table : ∀ l ∈ range 31, ∀ r ∈ range 31,
    0 < l → 0 < r → l+r ≤ 30 → l+r ≠ 12 →
    21*(l*r+(l+r)) + 20*(∑ a ∈ sieve (l+r), (l/a+r/a).choose 2) ≤
      20*(l+r).choose 2 + 42 + pureFee (l+r) := by
  set_option maxHeartbeats 5000000 in
    set_option maxRecDepth 6000 in decide +kernel

end ReserveGrid

end
end Conjectures.Erdos272
