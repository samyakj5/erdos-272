module

public import Conjectures.Erdos272.LagoonWitness

/-! Read the two clipping parameters for the larger witness alternative. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Lagoon
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open PairRay PairRay.DescentArm WorstPoint
variable {X B Y : Block} {p r m v L R b : ℕ}

open Mid (Policy)

def cut (b : Policy) (r : ℕ) := if r=0 then b.ep else r/100

def above (b : Policy) (k H Δ α β u r v : ℕ) : Bool :=
  let m := cut b r
  let t := r/10%10
  let q := r%10
  decide (b.ep ≤ m ∨ (H ≤ m ∧ b.ep ≤ b.N ∧ 2*(H-1) ≤ b.N ∧ 0 < H-1 ∧
    3*t ≤ k+1 ∧ 2 ≤ t ∧ t ≤ 8 ∧ 6 ≤ m+1 ∧ 3*q ≤ m+2 ∧ 2 ≤ q ∧ q ≤ 8 ∧
    total b.N b.M k (H-1) b.ep (m+1) t q Δ α β u ≤ v))

variable {b₀ : Policy}

theorem above_bound (hr : Atoll.Valid Δ α β u) (hb : Pine.Band n A α β)
    (h : Witness F n c B) (z : Second F c x Y) (hg : G ⊆ F) (l : Data n k A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ b₀.N)
    (hn : b₀.N ≤ n) (hM : n ≤ b₀.M) (hm : n ≤ 368)
    (hs : B.card ≤ b₀.ep) (hk : 6 ≤ k) (hH : Y.card ≤ H)
    (ha : above b₀ k H Δ α β u r v = true) (hv : cut b₀ r < B.card) :
    G.card*unit ≤ v*n^2 := by
  unfold above at ha
  dsimp only at ha
  simp only [decide_eq_true_eq] at ha
  rcases ha with he|⟨he,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩
  · omega
  exact (total_bound hr hb h z hg l hu hN hn hM hm hs h₁ hv (by omega)
    (Nat.sub_le_sub_right hH 1) h₂ h₃ hk h₄ h₅ h₆ h₇ h₈ h₉ h₁₀).trans
    (Nat.mul_le_mul_right _ h₁₁)

end ShortBound.Lagoon

end
end Conjectures.Erdos272
