module

public import Conjectures.Erdos272.DescentArmExcess
public import Conjectures.Erdos272.DescentScale

/-! Normalized charges after the external discount. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint
open Descent (scaled normalize)
variable {n N i t Q E k : ℕ} {x c u : ℤ} {F G : Family} {Y B : Block}
theorem Discount.all_scaled (hd : Discount n t Q E) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hk : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card)
    (hc : 2*Y.card ≤ n) (hl : 0 < N) (hn : N ≤ n) (hi : 0 < i) (hi' : i ≤ Y.card) :
    massSum G t*unit ≤ (Y.card^2+1)*scaled N i Q E*n :=
  normalize (hd.all h r hg hk hw hc) (by rw [sq]; omega) hl hn hi hi'

theorem Discount.rest_scaled (hd : Discount n t Q E) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hp : ∀ S ∈ G, c ∉ S) (hh : Y.card < B.card)
    (hy : Y.card-1 ≤ k) (hk : 2*k ≤ n)
    (hl : 0 < N) (hn : N ≤ n) (hi : 0 < i) (hi' : i ≤ k) :
    massSum G t*unit ≤ k^2*scaled N i Q E*n := by
  have hv := hd.rest h r hg hp hh hy hk
  apply normalize (k:=k) _ (le_of_eq (sq k).symm) hl hn hi hi'
  linarith only [hv,Nat.zero_le (k^2)]

end PairRay.DescentArm
end
end Conjectures.Erdos272
