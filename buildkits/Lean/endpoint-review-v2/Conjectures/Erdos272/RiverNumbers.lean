module

public import Conjectures.Erdos272.RiverFrame

/-! Two complementary estimates for the family of sets below the second threshold. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace WorstPoint.Dawn
open PairRay.DescentArm
open PairRay.Hit ShortBound
variable {n k t N i Q m : ℕ} {F G : Family} {B A E T X I Y P V Z : Block} {x c u : ℤ}

def delta (far : Bool) := if far then 3 else 2
def budget (far : Bool) (k r : ℕ) := if far then riverSlots k r else portSlots k r

variable {far : Bool} {j a b p r C : ℕ}

theorem room (far : Bool) (hk : 6 ≤ k) (hr : k ≤ r) :
    (k-1)*(k-delta far) ≤ budget far k r := by
  cases far <;> simp only [delta, budget, Bool.false_eq_true, ite_true, ite_false, portSlots, riverSlots] <;>
    zify [show 1 ≤ k by omega,show 2 ≤ k by omega,show 3 ≤ k by omega] at hr ⊢ <;> linarith only [hr]

theorem riverCount (hp : 1 ≤ j) (hj : j+3 ≤ k)
    (hf : far = false ∨ 2 ≤ j ∧ j+4 ≤ k)
    (ha : j+b = k ∧ j+a+2=k ∨ j+b+1=k ∧ a=b ∧ p=0)
    (hl : p ≤ 1) (hk : 6 ≤ k) (hr : k ≤ r) (hc : 2*k ≤ C) :
    2*budget far k r*(k-delta far)+2*(r+(j-1)*k+a*b+p)*C ≤
      j*k*(k+j)+2*k*(r-k)+a*b*(b+a+2*j)+2*budget far k r*C := by
  let U := r+(j-1)*k+a*b+p
  have h₁ : a*b+p ≤ (k-j-1)^2 := by
    zify [show 1 ≤ k-j by omega,show j ≤ k by omega] at ha hl ⊢
    rcases ha with ⟨hb,ha⟩|⟨hb,ha,hp'⟩
    · have hb' : (b:ℤ) = k-j := by omega
      have ha' : (a:ℤ) = k-j-2 := by omega
      rw [hb',ha']
      linarith
    have hb' : (b:ℤ) = k-j-1 := by omega
    rw [ha,hb',hp']
    exact le_of_eq (by ring)
  have hu : U ≤ budget far k r ∧
      j*(k-j-2)+U ≤ budget far k r+(delta far-1)*(k-delta far-1) := by
    unfold U
    cases far
    · simp only [delta, budget, Bool.false_eq_true, ite_false, portSlots]
      zify [hp,show 3 ≤ k by omega,show 1 ≤ k-j by omega,show 2 ≤ k-j by omega,
        show j ≤ k by omega,show 1 ≤ k by omega,show 1 ≤ k-2 by omega,show 2 ≤ k by omega] at h₁ ⊢
      constructor <;> nlinarith only [h₁,mul_nonneg (show (0:ℤ) ≤ j-1 by omega)
        (show (0:ℤ) ≤ k-j-3 by omega)]
    · have hf' := hf.resolve_left (by decide)
      simp only [delta, budget, ite_true, riverSlots]
      zify [hp,show 3 ≤ k by omega,show 1 ≤ k-j by omega,show 2 ≤ k-j by omega,
        show j ≤ k by omega,show 2 ≤ k by omega,show 1 ≤ k-3 by omega] at h₁ ⊢
      constructor <;> nlinarith only [h₁,mul_nonneg (show (0:ℤ) ≤ j-2 by omega)
        (show (0:ℤ) ≤ k-j-4 by omega)]
  have h₂ : k*((delta far-1)*(k-delta far-1))+2*(k-1)*p ≤
      2*(delta far-1)*budget far k r := by
    have hv := room far hk hr
    have hw := Nat.mul_le_mul_left (2*(k-1)) hl
    cases far <;> simp only [delta, Bool.false_eq_true, ite_false, ite_true] at hv ⊢ <;>
      zify [show 1 ≤ k by omega,show 2 ≤ k by omega,show 3 ≤ k by omega,
        show 1 ≤ k-2 by omega,show 1 ≤ k-3 by omega] at hv hw ⊢ <;>
      nlinarith only [hw,hv,mul_nonneg (show (0:ℤ) ≤ k-6 by omega) (show (0:ℤ) ≤ k-6 by omega),
        show (6:ℤ) ≤ k by omega]
  have h₃ : 2*(k-1)*U ≤ j*k*(k+j)+2*k*(r-k)+a*b*(b+a+2*j)+j*k*(k-j-2)+2*(k-1)*p := by
    have ha' : b+a+2*j+2=2*k := by omega
    unfold U
    zify [hp,hr,show 1 ≤ k by omega,show j ≤ k by omega,show 2 ≤ k-j by omega] at ha' ⊢
    linarith only [congrArg (fun t => t*(a:ℤ)*b) ha',show (k:ℤ) ≤ r by omega]
  have h₄ : (3*k-2)*budget far k r+2*U*C ≤ (3*k-2)*U+2*budget far k r*C := by
    have hh := hu.1
    zify [show 2 ≤ 3*k by omega] at hh hc ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (show (0:ℤ) ≤ 2*C-(3*k-2) by omega)]
  have hd : 1 ≤ delta far ∧ delta far ≤ k := by unfold delta; split <;> omega
  change 2*budget far k r*(k-delta far)+2*U*C ≤ _
  have hr' := Nat.mul_le_mul_left k hu.2
  zify [show 1 ≤ k by omega,hd.1,hd.2,show 2 ≤ 3*k by omega] at h₂ h₃ h₄ hr' ⊢
  linarith only [h₂,h₃,h₄,hr']

theorem riverScale {M L d : ℕ} (hm : M+L*d ≤ L*(n+1+Q)+(k-1)*m)
   (hl : (k-1)*d ≤ L) (hN : 0 < N) (hn : N ≤ n) (hi : 0 < i) (hi' : i ≤ d) :
    M*unit ≤ L*PairRay.Descent.scaled N i Q m*n := by
  have he : (k-1)*m ≤ L*up m i := by
    have hv := Nat.mul_le_mul_left (k-1) (up_ge (a:=m) hi)
    have hw := Nat.mul_le_mul_right (up m i) ((Nat.mul_le_mul_left (k-1) hi').trans hl)
    linarith only [hv,hw]
  have ha : Q+1+up m i ≤ PairRay.Descent.extra i Q m + (d) := by
    unfold PairRay.Descent.extra
    omega
  have hh : M ≤ L*(n+PairRay.Descent.extra i Q m) := by
    linarith only [he,hm,Nat.mul_le_mul_left L ha]
  have hb : PairRay.Descent.extra i Q m*unit ≤ up (PairRay.Descent.extra i Q m*unit) N*n :=
    (up_ge hN).trans (Nat.mul_le_mul_left _ hn)
  unfold PairRay.Descent.scaled
  linarith only [Nat.mul_le_mul_right unit hh,Nat.mul_le_mul_left L hb]



end WorstPoint.Dawn
end
end Conjectures.Erdos272

