module

public import Conjectures.Erdos272.SlopeSteps
public import Conjectures.Erdos272.MillCheck

/-! The cost of low fringes with the original quadratic row weights. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Slope

open Holes CloseRows
variable {a : ℤ} {Δ M N X τ u : ℕ} {C : ℕ → ℕ}

theorem incr (k t : ℕ) (hk : 2*t+2 ≤ k) :
    (t+1)*(k-1-(t+1)) = t*(k-1-t)+(k-2*t-2) := by
  zify [show 1 ≤ k by omega,show t+1 ≤ k-1 by omega,show t ≤ k-1 by omega,
    show 2*t ≤ k by omega,show 2 ≤ k-2*t by omega]
  ring

theorem split_weighted (S : Block) (hk : 2*t ≤ k) :
    rowWeight k t S + (∑ i ∈ range t, (if f S ≤ i then k-2*i-2 else 0)) =
      t*(k-1-t) := by
  induction t with
  | zero => simp [rowWeight,clipped]
  | succ t ih =>
    specialize ih (by omega)
    rw [sum_range_succ,incr _ _ (by omega)]
    have vv (i : ℕ) : rowWeight k i S = min i (f S) * (k-1-min i (f S)) := by
      rw [rowWeight,show clipped i S = min i (f S) from rfl,add_comm _ 1,Nat.sub_add_eq]
    rw [vv] at ih ⊢
    by_cases hh : f S ≤ t
    · simp only [min_eq_right hh,min_eq_right (le_trans hh (Nat.le_succ _)),ite_eq_left hh] at ih ⊢
      omega
    simp only [min_eq_left (show t ≤ f S by omega),min_eq_left (show t+1 ≤ f S by omega),ite_eq_right hh] at ih ⊢
    rw [incr _ _ (by omega)]
    omega

theorem layers_weighted (G : Family) (hk : 2*t ≤ k) :
    (∑ S ∈ G, rowWeight k t S) + (∑ i ∈ range t, (k-2*i-2)*(near G i).card) =
      (t*(k-1-t))*G.card := by
  have h (i : ℕ) : (k-2*i-2)*(near G i).card = ∑ S ∈ G, (if f S ≤ i then k-2*i-2 else 0) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    rfl
  simp_rw [h]
  rw [sum_comm (s:=range t),← sum_add_distrib]
  simp only [split_weighted _ hk,sum_const,smul_eq_mul]
  exact mul_comm ..

def loss (N M k t Δ : ℕ) : ℕ :=
  running (fun s => (k-2*s-2)*exactCost N M k s Δ) t

theorem full_weighted (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) (ht : 0 < t) :
    (t*(k-1-t)*G.card)*unit ≤ (∑ S ∈ G, rowWeight k t S)*unit + loss N M k t Δ * n^2 := by
  have hh (s : ℕ) (hs : s ∈ range t) := Nat.mul_le_mul_left (k-2*s-2)
    (direct (s:=s) h hN hn hM hu (by have := mem_range.mp hs; omega))
  rw [← layers_weighted G (by omega : 2*t ≤ k),add_mul,loss,running_eq]
  exact Nat.add_le_add_left (by simpa only [← mul_assoc,← sum_mul] using sum_le_sum hh) _

theorem weighted_moment (l : Data n k A G a) (he : ErrorBudget n C τ)
    (hv : τ*unit ≤ u*n^2) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (ht : t < k) (hf : n*Mill.square Δ u t ≤ 4*X*X) :
    (∑ S ∈ G, rowWeight k t S)*unit ≤ X*n^2 := by
  have h₀ := he.moment l.good l.inside subset_union_right (fun _ hi => (l.atlas.line hi).ap)
    subset_union_left (fun _ hs => l.big hs) ht
  have h₁ := (Nat.mul_le_mul_right (unit^2) h₀).trans (Mill.shifted_moment l.atlas hu hv t)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  nlinarith only [h₁,Nat.mul_le_mul_right (n^4) hf]

end ShortBound.Slope
end
end Conjectures.Erdos272


