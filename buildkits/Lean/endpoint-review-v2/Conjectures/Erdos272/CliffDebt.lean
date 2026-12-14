module

public import Conjectures.Erdos272.CliffMoment
public import Conjectures.Erdos272.SwellDebt

/-! Use the reduced local charge for the center column. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Swell
open Tidal

open Holes ShortBound
open scoped Classical
variable {δ n m k t z u L N M p Δ β α X J : ℕ} {A G F H K : Family} {a b c d x y w : ℤ} {S T D : Block}

theorem cliff_center (l : Data n k A G a) (hc : c ∈ board n)
    (hv : PairRay.Cliff.Budget n (k+δ) t u)
    (ht : t+1 < k) :
    (∑ S ∈ through G c, clipped t S)*unit ≤ charge k t u*n^2 := by
  have h₀ := sum_le_sum (s:=through G c)
    (fun _ hs => single_cost (l.big (through_sub G c hs)) (by omega : t < k) δ)
  rw [← mul_sum] at h₀
  have h₁ := hv.admit l.good l.inside subset_union_right (fun _ hi => (l.atlas.line hi).ap)
    subset_union_left (fun _ hs => l.big hs) (by omega : t < k) hc
  have hd : 0 < 2*(k-1-t) := by omega
  have h₂ : unit+2*t*u ≤ charge k t u*(2*(k-1-t)) := up_ge hd
  unfold mass at h₁
  apply mul_cancel hd
  nlinarith only [Nat.mul_le_mul_right (2*unit) h₀,h₁,
    Nat.mul_le_mul_right unit (exposed_le n A c),
    Nat.mul_le_mul_right (n^2) h₂]

end Swell

end
end Conjectures.Erdos272
