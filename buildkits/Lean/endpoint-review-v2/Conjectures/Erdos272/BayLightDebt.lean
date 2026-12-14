module

public import Conjectures.Erdos272.TidalBonus
public import Conjectures.Erdos272.Shoal
public import Conjectures.Erdos272.CliffBands
public import Conjectures.Erdos272.SwellDebt

/-! The exceptional rows pay for a single center column. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace BayLightDebt
open Swell
open Tidal
open scoped Classical
open Holes ShortBound
variable {n m k t z u L δ N M Δ α β σ : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


def loss (N M k t Δ lo hi σ δ u : ℕ) :=
  Shoal.loss N M k t Δ lo hi σ +
    δ*(Shoal.cost N M k M t Δ lo hi σ + charge k t u)

theorem full (hcR : Shoal.Valid Δ α β σ) (hcN : 300 ≤ N)
    (hband : Pine.Band n A α β) (l : Data n k A G a) (hs : 6 ≤ k)
    (hn : N ≤ n) (hM : n ≤ M) (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1)
    (hc : c ∈ board n) (hh : ∀ S ∈ G, c ∉ S → k+δ ≤ S.card)
    (hv : PairRay.Cliff.Budget n (k+δ) t u) :
    (t*(k+δ-1-t)*G.card)*unit ≤ (∑ S ∈ G, adaptive (k+δ) t S)*unit +
      loss N M k t Δ α β σ δ u*n^2 := by
  have h₀ := Shoal.full_weighted hcR hcN hband l hs hn hM hu hk
  have h₁ := Shoal.normal_direct hcR hcN hband l hs hn hM hu hk
  have h₂ := cliff_center l hc hv (by omega : t+1 < k)
  have h₃ := reserve l c hh (by omega : t < k)
  have h₄ := layers G t
  rw [running_eq] at h₁
  rw [show k+δ-1-t=k-1-t+δ by omega]
  unfold loss
  nlinarith only [h₀,Nat.mul_le_mul_left δ h₁,Nat.mul_le_mul_left δ h₂,
    Nat.mul_le_mul_right unit h₃,congrArg (fun x => δ*x*unit) h₄]

end BayLightDebt

end
end Conjectures.Erdos272
