module

public import Conjectures.Erdos272.BasinVisible

/-! An interior label lies to one side of every core when the exterior is short. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}

def Safe (n k s d : ℕ) (A : Family) (a : ℤ) : Prop :=
  Wide A a s d ∧ 3*s+3 ≤ k ∧ (exterior n A).card < (k-2*s-2)*d

theorem far (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hsafe : Safe n k s d A a)
    (hr : z ∈ region A) :
    z ≤ lo (core S)-d ∨ hi (core S)+d ≤ z := by
  by_contra! hn
  have ho := orientation l h hf hs hz hsafe.1 hsafe.2.1 hr hn.1 hn.2
  have := sides n A a
  have := hsafe.2.2
  omega

end ShortBound.Basin

end
end Conjectures.Erdos272
