module

public import Conjectures.Erdos272.ReefJoint

/-! Optimize the contribution of both pitches after the prefix saving. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Reef
open Holes CloseRows Ledge
open scoped Classical
variable {n d e s k t q i j g b N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


set_option maxHeartbeats 1100000

def slope (b g : ℕ) := 2*b+3*g
def total (s b g : ℕ) := 5*b+2*g+(s+1)*slope b g

theorem arithmetic {B X W Y C Q : ℕ}
    (hC : C=5*B+2*g+(s+1)*Q)
    (he : W+Y=(s+1)*X)
    (hh : 2*B ≤ X → X^2+6*B^2 ≤ (5*B+2*g)*X+Q*Y) :
    4*Q*W+24*B^2 ≤ C^2 := by
  by_cases h : 2*B ≤ X
  · have h₁ : X^2+6*B^2+Q*W ≤ C*X := by
      rw [hC]
      nlinarith only [hh h,congrArg (fun a => Q*a) he]
    have h₂ := Nat.mul_le_mul_left 4 h₁
    zify at h₂ ⊢
    nlinarith only [h₂,sq_nonneg ((C:ℤ)-2*X)]
  have h₁ : W ≤ (s+1)*(2*B) := by
    have := Nat.mul_le_mul_left (s+1) (show X ≤ 2*B by omega)
    omega
  have h₂ := Nat.mul_le_mul_left (4*Q) h₁
  zify at h₂ hC ⊢
  nlinarith only [h₂,sq_nonneg ((C:ℤ)-4*B),congrArg (fun a => (B:ℤ)*a) hC,
    show (0:ℤ) ≤ (B:ℤ)*g by positivity]

theorem bound {r : ℕ} (h : Run n k s d (duo G s d)) (hl : 3*s+2 ≤ k)
    (hv : ∀ S ∈ duo G s d, ∃ z ∈ V, z ∈ fringe S)
    (hg : ∀ z, (fans (duo G s d) z).card ≤ g)
    (hb : (V.card+toll d)*unit ≤ b*n)
    (hr : g*unit ≤ r*n) (hp : 0 < b*n) (hn : 0 < n) :
    4*slope b r*((volume G (s+1) d+volume G (s+1) (2*d))*unit)+24*b^2*n ≤
      (total s b r)^2*n := by
  let X := (duo G s d).card*unit
  let W := (volume G (s+1) d+volume G (s+1) (2*d))*unit
  let Y := (∑ S ∈ duo G s d, f S)*unit
  have he : W+Y = (s+1)*X := by
    have he := layer_sum G s d
    rw [sum_eq G _ h.pos] at he
    unfold W Y X
    rw [← add_mul,he,mul_assoc]
  have hh (hm : 2*(b*n) ≤ X) :
      X^2+6*(b*n)^2 ≤ (5*(b*n)+2*(r*n))*X+(slope b r*n)*Y := by
    refine (crowded h hl hv hg hb hp hm).trans ?_
    refine Nat.add_le_add (Nat.mul_le_mul_right _ (by
      nlinarith only [hr])) (Nat.mul_le_mul_right _ ?_)
    unfold slope
    nlinarith only [hr]
  have hC : total s b r*n = 5*(b*n)+2*(r*n)+(s+1)*(slope b r*n) := by
    unfold total; ring
  have hh' := arithmetic hC he hh
  apply Nat.le_of_mul_le_mul_right _ hn
  unfold W at hh'
  nlinarith only [hh']

end ShortBound.Reef
end
end Conjectures.Erdos272
