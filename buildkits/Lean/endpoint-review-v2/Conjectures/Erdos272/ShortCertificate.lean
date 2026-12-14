module

public import Conjectures.Erdos272.RateMoment

/-! The certificate tests inequalities at upper endpoints and covers closed ranges down to zero. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound

/-- H = 0 marks a final band with no upper endpoint. -/
def upper (h H : ℕ) := h ≤ H ∨ H = 0
def rootRate (H : ℕ) := if H = 0 then 40000 else min 40000 (up (H*unit) 5000)
def cap : ℕ := 87000
def target (H low : ℕ) := cap + low - rootRate H

def options (k H Δ t X : ℕ) : Bool :=
  decide (H ≠ 0 ∧
    ((H*H)*factor t ≤ 5000*X ∨
      (t+1 < k ∧ (H*H)*factor t*squareFactor Δ t ≤ 4*(k-1-t)*(k-1-t)*X*X*X))) ||
  decide (t+1 < k ∧ k*(unit+error t) ≤ 2*(k-1-t)*X)

/-- Each triple is (next lower endpoint, clipping level, number of bins). -/
abbrev Row := ℕ × ℕ × ℕ
def rowOK (k H Δ low t r : ℕ) : Bool :=
  let P := cost k t Δ r
  let M := target H low*t
  decide (0 < t ∧ 0 < r ∧ 3*t ≤ k+1 ∧ P ≤ M) && options k H Δ t (M-P)

def validates (k H : ℕ) : ℕ → List Row → Bool
  | _, [] => false
  | Δ, (low,t,r)::rs =>
    rowOK k H Δ low t r && (decide (low = 0) || validates k H low rs)

end ShortBound

end
end Conjectures.Erdos272
