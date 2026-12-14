module

public import LeanNext.TriangleAbsent
public import LeanNext.TrianglePresent

/-!
paper/tex/pairs.tex, Proposition pairs-pre, lines 567–597. The only
numerical input for triangles concerns strictly positive excesses
on boards of size 22 through 51. It is independent of any family.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TriangleBridge
open Finset
open scoped BigOperators Classical
noncomputable section

variable {n m : ℕ} {x y z : ℤ} {F : Family}

def total (n : ℕ) (x y z : ℤ) : ℕ :=
  (∑ d ∈ Icc 1 ((n-1)/2), TriangleGrid.cost n d x y z) + 3*(n-1)

def correction (n : ℕ) (x y z : ℤ) : Prop :=
  ∃ a b : ℤ, ((a = x ∧ b = y) ∨ (a = y ∧ b = z)) ∧
    total n x y z ≤ szabo n + min (TriangleAbsent.longCount n a b)
      (n-5-PairRay.exceptionCost (b-a).natAbs)

/-- The adjacent pair in the sorted list need only pay both possible
deductions. Either adjacent pair is permitted. -/
def Excess (n : ℕ) : Prop :=
  22 ≤ n → n ≤ 51 → ∀ x y z : ℤ, 1 ≤ x → x < y → y < z → z ≤ (n:ℤ) →
    szabo n < total n x y z → correction n x y z

theorem corrected (hf : Good F) (hb : Inside (m+1) F)
    (ht : PairShape.Triangle F (m+1) x y z) (hm : 21 ≤ m)
    (proof : correction (m+1) x y z) : F.card ≤ szabo (m+1) := by
  obtain ⟨a,b,pair,test⟩ := proof
  unfold total at test
  rw [Nat.add_sub_cancel] at test
  by_cases present : ∃ S ∈ F, Line S 1 ∧ m+1-3 ≤ S.card ∧ a ∈ S ∧ b ∈ S
  · have h := TrianglePresent.present_bound hf hb ht hm pair present
    omega
  have h := TriangleAbsent.absent_bound hf hb ht hm pair present
  omega

/-- Large boards use the global progression estimate. Small boards
first pay all triangles within the filtered grid bound. -/
theorem bound (hf : Good F) (hb : Inside n F) (ht : PairShape.Triangle F n x y z)
    (lo : 22 ≤ n) (proof : Excess n) : F.card ≤ szabo n := by
  by_cases large : 52 ≤ n
  · exact TriangleCost.bound_of_cover hf hb large ht.lt_xy.ne
      (ht.lt_xy.trans ht.lt_yz).ne ht.lt_yz.ne ht.cover
  cases n with
  | zero => omega
  | succ m =>
    have h : F.card ≤ total (m+1) x y z := by
      unfold total
      rw [Nat.add_sub_cancel]
      exact TriangleGrid.triangle_bound hf hb ht
    rcases le_or_gt (total (m+1) x y z) (szabo (m+1)) with small|excess
    · exact h.trans small
    exact corrected hf hb ht (by omega) (proof lo (by omega) x y z
      (mem_board.mp ht.x_mem).1 ht.lt_xy ht.lt_yz (mem_board.mp ht.z_mem).2 excess)

end
end Conjectures.Erdos272.Middle.TriangleBridge
