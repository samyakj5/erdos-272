module

public import Conjectures.Erdos272.ReduceFerrers
public import Conjectures.Erdos272.ReduceLayer

/-! Integer scaling of the two rectangle estimates. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Finer
open Holes
variable {a : ℤ} {Q i Δ L z₀ r N v E w₀ D : ℕ}

theorem between (hn : 2000 ≤ n) (hz : z₀*n ≤ unit*L) :
    ∃ y : ℕ, y ≤ L ∧ z₀*n ≤ unit*y ∧ unit*y ≤ (z₀+500)*n := by
  refine ⟨up (z₀*n) unit,?_,?_,?_⟩
  · unfold up unit at *
    omega
  · rw [mul_comm unit]
    exact up_ge (by decide)
  rw [mul_comm unit,add_mul]
  have ha := Nat.div_mul_le_self (z₀*n+unit-1) unit
  unfold up unit at *
  omega

theorem precise_threshold (hn : 0 < n) (hu : D*unit ≤ 4*Δ*n^2)
    (hz : z₀*n ≤ unit * L) (hl : 2*L ≤ n)
    (hp : 4*Δ*unit+z₀^2 < 2*z₀*unit) :
    D+L^2 < 2*L*n := by
  have he : 2*(z₀*n)*(unit*n)+(unit*L)^2 ≤ 2*(unit*L)*(unit*n)+(z₀*n)^2 := by
    zify at hz hl ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz)
      (sub_nonneg.mpr (show (z₀:ℤ)*n+(unit:ℤ)*L ≤ 2*(unit:ℤ)*n by
        nlinarith only [hz,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℤ) unit),
          mul_nonneg (Nat.cast_nonneg (α:=ℤ) unit) (Nat.cast_nonneg n)]))]
  have hu' := Nat.mul_le_mul_right unit hu
  have hp' := Nat.mul_lt_mul_of_pos_right hp (show 0 < n^2 by positivity)
  apply Nat.lt_of_mul_lt_mul_right (a:=unit^2)
  nlinarith only [he,hu',hp']

theorem coarse (hn : 0 < n) (hu : D*unit ≤ 4*Δ*n^2)
    (hz : z₀*n ≤ unit*L) (hy : unit*L ≤ (z₀+500)*n)
    (hp : 0 < z₀) (he : 4*L*e ≤ D+4*L^2) :
    e*unit ≤ (z₀+500+up (Δ*unit) z₀)*n := by
  have ha := up_ge (a:=Δ*unit) hp
  by_cases hl : e ≤ L
  · rw [add_mul]
    have hh := Nat.mul_le_mul_right unit hl
    rw [mul_comm L] at hh
    omega
  have he' : 4*L*(e-L) ≤ D := by
    have h₁ : e-L+L=e := by omega
    nlinarith only [congrArg (fun x => 4*L*x) h₁,he]
  have hf : (e-L)*unit ≤ up (Δ*unit) z₀*n := by
    apply mul_cancel (show 0 < 4*z₀*n by positivity)
    nlinarith only [Nat.mul_le_mul_right (4*(e-L)*unit) hz,
      Nat.mul_le_mul_right (unit^2) he',Nat.mul_le_mul_right unit hu,
      Nat.mul_le_mul_right (4*n^2) ha]
  rw [add_mul]
  nlinarith only [hy,hf,congrArg (fun x => x*unit) (show e-L+L=e by omega)]

theorem sharp (hu : D*unit ≤ 4*Δ*n^2)
    (hz : z₀*n ≤ unit*L) (he : e < L) (hv : 4*L*e ≤ D+2*e^2)
    (hE : 4*Δ*unit+2*E^2 ≤ 4*z₀*E) :
    e*unit ≤ E*n := by
  by_contra! h
  have hb : E*n < unit*e := by rwa [mul_comm unit]
  have hi : unit*e < unit*L := Nat.mul_lt_mul_of_pos_left he (by decide)
  have hm : 4*(unit*L)*(E*n)+2*(unit*e)^2 < 4*(unit*L)*(unit*e)+2*(E*n)^2 := by
    zify at hi hb ⊢
    nlinarith only [mul_pos (sub_pos.mpr hb) (sub_pos.mpr
      (show (unit:ℤ)*e+(E:ℤ)*n < 2*(unit:ℤ)*L by linarith only [hi,hb]))]
  nlinarith only [hm,Nat.mul_le_mul_right (unit^2) hv,
    Nat.mul_le_mul_right unit hu,Nat.mul_le_mul_right (4*E*n) hz,
    Nat.mul_le_mul_right (n^2) hE]

end ShortBound.Finer

end
end Conjectures.Erdos272
