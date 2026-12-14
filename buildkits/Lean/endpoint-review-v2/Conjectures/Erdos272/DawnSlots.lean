module

public import Conjectures.Erdos272.DawnDivide
public import Conjectures.Erdos272.DescentGramPair

/-! Slot savings for a crowded bottom layer. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint.Dawn
variable {k j a b C r : ℕ}

def slots (k r : ℕ) := (k-1)*(k-3)+r+2

theorem enough (hk : 4 ≤ k) (hr : k ≤ r) : k*(k-3) ≤ slots k r := by
  unfold slots
  zify [show 1 ≤ k by omega,show 3 ≤ k by omega] at hr ⊢
  linarith

theorem cover (hp : 1 ≤ j) (hj : j+3 ≤ k)
    (ha : j+b = k ∧ j+a+2=k ∨ 2 ≤ j ∧ j+b+1=k ∧ a=b)
    (hr : k ≤ r) (hc : 2*k ≤ C) :
    2*slots k r*(k-3)+2*(r+(j-1)*k+a*b+1)*C ≤
      j*k*(k+j)+2*k*(r-k)+a*b*(b+a+2*j)+2*slots k r*C := by
  let U := r+(j-1)*k+a*b+1
  have h₁ : a*b ≤ (k-j-1)^2 := by
    zify [show 1 ≤ k-j by omega,show j ≤ k by omega] at ha ⊢
    rcases ha with ⟨hb,ha⟩|⟨_,hb,ha⟩
    · have hb' : (b:ℤ) = k-j := by omega
      have ha' : (a:ℤ) = k-j-2 := by omega
      rw [hb',ha']
      linarith
    have hb' : (b:ℤ) = k-j-1 := by omega
    rw [ha,hb']
    exact le_of_eq (by ring)
  have hu : U ≤ slots k r := by
    unfold U slots
    zify [hp,show 3 ≤ k by omega,show 1 ≤ k by omega,show 1 ≤ k-j by omega,
      show j ≤ k by omega] at h₁ ⊢
    nlinarith only [h₁,mul_nonneg (show (0:ℤ) ≤ j-1 by omega) (show (0:ℤ) ≤ k-j-3 by omega)]
  have h₂ : j*(k-j)+U+8 ≤ slots k r+3*k := by
    unfold U slots
    zify [hp,show 3 ≤ k by omega,show 1 ≤ k by omega,show 1 ≤ k-j by omega,
      show j ≤ k by omega] at h₁ ⊢
    nlinarith only [h₁,show (j:ℤ)+3 ≤ k by omega]
  have h₃ : 3*k*k ≤ 4*slots k r + 8*k := by
    have h := enough (by omega) hr
    zify [show 3 ≤ k by omega] at h ⊢
    nlinarith only [h,mul_nonneg (Int.natCast_nonneg k) (show (0:ℤ) ≤ k-4 by omega)]
  have h₄ : 2*(k-1)*U ≤ j*k*(k+j)+2*k*(r-k)+a*b*(b+a+2*j)+j*k*(k-j) := by
    have ha' : b+a+2*j+2=2*k := by omega
    unfold U
    zify [hp,hr,show 1 ≤ k by omega,show j ≤ k by omega] at ha' ⊢
    nlinarith only [congrArg (fun t => t*(a:ℤ)*b) ha',
      mul_nonneg (show (0:ℤ) ≤ j-1 by omega) (Int.natCast_nonneg k),
      show (k:ℤ) ≤ r by omega]
  have h₅ : 3*k*slots k r+2*U*C ≤ 3*k*U+2*slots k r*C := by
    zify at hu hc ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show (0:ℤ) ≤ 2*C-3*k by omega)]
  have hx := congrArg (fun t => t*slots k r) (Nat.sub_add_cancel (show 3 ≤ k by omega))
  have hy := congrArg (fun t => t*U) (Nat.sub_add_cancel (show 1 ≤ k by omega))
  change 2*slots k r*(k-3)+2*U*C ≤ _
  linarith only [h₄,Nat.mul_le_mul_right k h₂,h₃,h₅,hx,hy,hu]
end WorstPoint.Dawn
end
end Conjectures.Erdos272
