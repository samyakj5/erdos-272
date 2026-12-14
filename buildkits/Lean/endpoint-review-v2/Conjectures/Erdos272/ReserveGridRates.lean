module

public import Conjectures.Erdos272.ReserveGridBasic

/-! The two local arithmetic estimates used in the grid allocation. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}


/-- A step with rooted regular sets only. The integer cost uses units of 1/20. -/
def RootedEstimate (n d cost : ℕ) : Prop :=
  ∀ (U : Pool) (l r : ℕ), Grid U l r → (l+r)*d < n →
    21*U.card ≤ 20*(bills U l r).card + cost

/-- A step with at least one aligned regular avoider. -/
def MixedEstimate (n d cost : ℕ) : Prop :=
  ∀ (U G : Pool) (α p q β : ℤ) (l r : ℕ),
    (Grid U l r ∨ (U = ∅ ∧ l = 0 ∧ r = 0)) → (l+r)*d < n →
    Window G α p q β → β*(d:ℤ) < n → (∀ e ∈ U, p ≤ e.2) →
    21*(U.card+G.card) + 20*(spare G α p q β).card ≤
      20*(bills U l r ∪ reserved G α p q β).card + cost

end ReserveGrid

end
end Conjectures.Erdos272
