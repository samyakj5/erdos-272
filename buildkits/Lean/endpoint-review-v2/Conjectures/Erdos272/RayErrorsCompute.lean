module

public import Conjectures.Erdos272.RayErrorsMax

/-! An elementary computation of the finite harmonic prefix in the ray costs. -/

@[expose] public section
namespace Conjectures.Erdos272.PairRay.RayErrors
open Finset
noncomputable section
open scoped BigOperators

def tally : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | fuel+1, p, n =>
      if n ≤ 1 then 0 else
      if n < p*p then 1 else
      if n % p = 0 then
        tally fuel p (n/p) + if n/p % p = 0 then 0 else 1
      else
        tally fuel (advance p) n

def tallyCost (n : ℕ) : ℕ :=
  let k := tally 55 2 n
  (if 2 ≤ k then 1 else 0)+2*k

def scale : ℕ := 1000000

def fee (lo hi d : ℕ) : ℕ :=
  if hi = 0 then scale/d+1 else min (scale/d+1) ((hi/d)*scale/lo+1)

def prefixSum (lo hi : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixSum lo hi n + tallyCost (n+1) * fee lo hi (n+1)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem closed_checks :
    prefixSum 5000 5100 5000 ≤ 32500000 ∧
    prefixSum 5100 5300 5000 ≤ 32650000 ∧
    prefixSum 5300 5700 5000 ≤ 32950000 ∧
    prefixSum 5700 6500 5000 ≤ 33550000 ∧
    prefixSum 6500 0 5000 ≤ 34750000 := by decide +kernel

end
end Conjectures.Erdos272.PairRay.RayErrors
