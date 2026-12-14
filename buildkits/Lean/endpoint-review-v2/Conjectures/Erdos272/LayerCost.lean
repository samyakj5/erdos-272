module

public import Conjectures.Erdos272.SplitSteps

/-! The exact geometric loss from clipping the weights is counted one layer at a time. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound

open Holes CloseRows
variable {a : ℤ} {r Δ : ℕ}

theorem split_weight (S : Block) (t : ℕ) :
    clipped t S + (∑ i ∈ range t, (if f S ≤ i then 1 else 0 : ℕ)) = t := by
  induction t with
  | zero => simp [clipped]
  | succ t ih =>
    rw [sum_range_succ]
    change min (t+1) (f S) + _ = _
    change min t (f S) + _ = _ at ih
    split <;> omega

theorem layers (G : Family) (t : ℕ) :
    (∑ S ∈ G, clipped t S) + (∑ i ∈ range t, (near G i).card) = t*G.card := by
  have h (i : ℕ) : (near G i).card = ∑ S ∈ G, (if f S ≤ i then 1 else 0 : ℕ) := by
    simp [near]
  simp_rw [h]
  rw [sum_comm (s:=range t),← sum_add_distrib]
  simp only [split_weight,sum_const,smul_eq_mul,mul_comm]

theorem Data.full_count (h : Data n k A G a) (hn : 5000 ≤ n) (hr : 0 < r)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) :
    (t*G.card)*unit ≤ (∑ S ∈ G, clipped t S)*unit + cost k t Δ r * n^2 := by
  have hh (s : ℕ) (hs : s ∈ range t) := h.count (s:=s) hn hr hu
    (by have := mem_range.mp hs; omega)
  rw [← layers,add_mul,cost,running_eq]
  exact Nat.add_le_add_left (by simpa only [← sum_mul] using sum_le_sum hh) _

theorem basic_weight (S : Block) (h t : ℕ) :
    (h-1-t)*clipped t S ≤ rowWeight h t S := by
  rw [rowWeight,mul_comm]
  have ht : clipped t S ≤ t := min_le_left ..
  exact Nat.mul_le_mul_left _ (by omega)

def massSum (G : Family) (t : ℕ) := ∑ S ∈ G, clipped t S

theorem weight (G : Family) (h t : ℕ) :
    (h-1-t)*massSum G t ≤ ∑ S ∈ G, rowWeight h t S := by
  rw [massSum,mul_sum]
  exact sum_le_sum (fun _ _ => basic_weight ..)

end ShortBound

end
end Conjectures.Erdos272
