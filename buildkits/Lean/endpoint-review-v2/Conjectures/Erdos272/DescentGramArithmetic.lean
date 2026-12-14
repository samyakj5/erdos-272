module

public import Conjectures.Erdos272.DescentGramCommon

/-! Bounding partially overlapping slot counts by their largest endpoint. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint.Gram
open scoped Classical
variable {k r j a b C E m : ℕ}

def slots (k r : ℕ) := (k-1)*(k-2)+r+2

theorem lower (hk : 4 ≤ k) (hr : k ≤ r) : k*(k-2) ≤ slots k r := by
  unfold slots
  zify [show 2 ≤ k by omega,show 1 ≤ k by omega] at hr ⊢
  linarith

theorem cover (hp : 1 ≤ j) (hb : 2 ≤ b) (hj : j+b=k)
    (ha : (2 ≤ j ∧ a=b) ∨ a+1=b) (hk : 4 ≤ k) (hr : k ≤ r) (hc : 2*k ≤ C) :
    2*slots k r*(k-2)+2*(r+(j-1)*k+a*b)*C ≤
      j*k*(k+j)+2*k*(r-k)+a*b*(b+a+2*j)+2*slots k r*C := by
  let U := r+(j-1)*k+a*b
  have hu : U ≤ slots k r := by
    unfold U slots
    zify [hp,show 2 ≤ k by omega,show 1 ≤ k by omega] at hb hj ha ⊢
    rcases ha with ⟨ht,he⟩|ha
    · rw [← hj,he]
      nlinarith only [mul_nonneg (show 0 ≤ (j:ℤ)-2 by omega) (show 0 ≤ (b:ℤ)-2 by omega)]
    rw [← hj]
    nlinarith only [mul_nonneg (show 0 ≤ (j:ℤ)-1 by omega) (show 0 ≤ (b:ℤ)-2 by omega),
      congrArg (fun x => x*(b:ℤ)) ha]
  have he : 2*k*U ≤ j*k*(k+j)+2*k*(r-k)+a*b*(b+a+2*j)+j*b*k+k*k := by
    unfold U
    zify [hr,hp] at hj ha ⊢
    rw [← hj]
    have hj' := Int.natCast_nonneg j
    have hb' := Int.natCast_nonneg b
    rcases ha with ⟨_,he⟩|ha
    · rw [he]
      nlinarith only [sq_nonneg ((j:ℤ)+b)]
    linarith only [congrArg (fun x => x*(b:ℤ)*a) ha,
      congrArg (fun x => x*(b:ℤ)) ha,sq_nonneg (j:ℤ),mul_nonneg hj' hb',hb']
  have h₁ : j*b+U ≤ 2*k-4+slots k r := by
    unfold U slots
    zify [hp,show 4 ≤ 2*k by omega,show 2 ≤ k by omega,show 1 ≤ k by omega] at hj ha ⊢
    rw [← hj]
    rcases ha with ⟨_,he⟩|ha
    · rw [he]
      exact le_of_eq (by ring)
    linarith only [congrArg (fun x => x*(b:ℤ)) ha,Int.natCast_nonneg b]
  have h₂ : (2*k-4)*k+k*k ≤ 4*slots k r := by
    have hl := lower hk hr
    zify [show 4 ≤ 2*k by omega,show 2 ≤ k by omega] at hl ⊢
    nlinarith only [hl,mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ (k:ℤ)-4 by omega)]
  have h₃ : 3*k*slots k r+2*U*C ≤ 3*k*U+2*slots k r*C := by
    zify at hu hc ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show (0:ℤ) ≤ 2*C-3*k by omega)]
  have h₄ := congrArg (fun x => x*slots k r) (Nat.sub_add_cancel (show 2 ≤ k by omega))
  change 2*slots k r*(k-2)+2*U*C ≤ _
  linarith only [he,h₂,h₃,h₄,Nat.mul_le_mul_right k h₁]

end WorstPoint.Gram

end
end Conjectures.Erdos272
