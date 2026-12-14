module

public import Conjectures.Erdos272.CrestPrior

/-! Credit the earlier layer labels against the tangent charge. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Crest
open Holes CloseRows
open scoped Classical
variable {n k d s t g N M H Δ lo hi u : ℕ} {x a : ℤ} {A F G : Family} {S T Z V : Block}
variable {w b C P B v Q r m L Y U : ℕ}

open Pine (units)
def credit (m s U Y L : ℕ) := max L ((Y-running earlier s*U)/(m-1))

theorem rebate (hv : 5 ≤ m) (hw : 160 ≤ w)
    (hp : P*unit ≤ B*unit+Y*n) (h₀ : L*n ≤ B*unit)
    (h₁ : P ≤ m*B + running earlier s*g) (hg : g*unit ≤ U*n) :
    (w-128)*(P*unit)+128*(credit m s U Y L*n) ≤ w*(B*unit)+(w-128)*(Y*n) := by
  let c := credit m s U Y L
  have hw' := Nat.sub_add_cancel (show 128 ≤ w by omega)
  by_cases he : c*n ≤ B*unit
  · change _ + 128*(c*n) ≤ _
    nlinarith only [Nat.mul_le_mul_left (w-128) hp,he,congrArg (fun t => t*(B*unit)) hw']
  have hc : L < c := by
    by_contra! h
    exact he ((Nat.mul_le_mul_right _ h).trans h₀)
  have hm : running earlier s*U ≤ Y := by
    by_contra! h
    simp [c,credit,Nat.sub_eq_zero_of_le h.le] at hc
  have hh : (m-1)*c + running earlier s*U ≤ Y := by
    have hl : L < (Y-running earlier s*U)/(m-1) := by unfold c credit at hc; omega
    rw [show c=(Y-running earlier s*U)/(m-1) from max_eq_right hl.le]
    exact Nat.le_sub_iff_add_le hm |>.mp (Nat.mul_div_le _ _)
  have hp' : P*unit+(m-1)*(c*n) ≤ m*(B*unit)+Y*n := by
    nlinarith only [Nat.mul_le_mul_right unit h₁,Nat.mul_le_mul_left (running earlier s) hg,
      Nat.mul_le_mul_right n hh]
  have hv' : 128 ≤ (w-128)*(m-1) :=
    (show 128 ≤ 32*4 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
  change _ + 128*(c*n) ≤ _
  zify [show 128 ≤ w by omega,show 1 ≤ m by omega] at hv' he hp' ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hp' (show (0:ℤ) ≤ w-128 by omega),
    mul_nonneg (sub_nonneg.mpr hv') (show (0:ℤ) ≤ c*n-B*unit by omega)]

end ShortBound.Crest
end
end Conjectures.Erdos272
