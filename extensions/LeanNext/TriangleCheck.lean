module

public import LeanNext.TriangleData
public import LeanNext.TriangleAbsent
public import LeanNext.PairDiscard

/-!
The small triangle tests of Proposition prop:pairs-pre, paper/tex/pairs.tex
575–597. Convert integer board endpoints to nonnegative gaps and prove
the short-circuit checks sufficient. The returned pair works for both
the absent and present alternatives.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TriangleCheck
open Finset TriangleData
open scoped BigOperators
noncomputable section

variable {m l a b r d j : ℕ} {x y z : ℤ} {F : Family}

private theorem tail_mono {f g : ℕ → ℕ} (hle : ∀ d, f d ≤ g d) (j : ℕ) :
    tail f j ≤ tail g j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [tail,tail]
    exact Nat.add_le_add ih (hle _)

private theorem tail_eq (f : ℕ → ℕ) (j : ℕ) :
    (∑ d ∈ Icc 1 (j+1), f d) = f 1 + tail f j := by
  induction j with
  | zero => simp [tail]
  | succ j ih => rw [sum_Icc_succ_top (by omega),ih,tail,add_assoc]

private theorem step_le (m l a b r d : ℕ) : TriangleData.step m l a b r d ≤ coarse m a b d := by
  unfold coarse
  split
  · exact min_le_left _ _
  · rename_i none
    have ha : a%d ≠ 0 := fun h => none (.inl h)
    have hb : b%d ≠ 0 := fun h => none (.inr (.inl h))
    have hc : (a+b)%d ≠ 0 := fun h => none (.inr (.inr h))
    simp [TriangleData.step,ha,hb,hc]

private theorem coarse_le (m a b d : ℕ) : coarse m a b d ≤ TriangleCost.cap (m/d) := by
  unfold coarse
  split
  · exact le_rfl
  · exact Nat.zero_le _

/-- At step one the overlap of the two possible rectangles
gives a saving of the product of the two interior gaps. -/
private theorem ordinary (ha : 1 ≤ a) (hb : 1 ≤ b) :
    TriangleData.step m l a b r 1 + a*b ≤ TriangleData.middle l a b r := by
  unfold TriangleData.step
  refine le_trans (Nat.add_le_add_right (min_le_right _ _) _) ?_
  simp only [TriangleData.grid, Nat.mod_one, ite_eq_left True.intro,
    Nat.div_one, ite_eq_right (show a+b ≠ 1 by omega)]
  have small : (1+l)*(1+r) ≤ (1+l)*(1+(b+r)) := Nat.mul_le_mul_left _ (by omega)
  have eq : (1+l)*(1+(b+r)) + (1+(l+a))*(1+r) + a*b =
      TriangleData.middle l a b r + (1+l)*(1+r) := by unfold TriangleData.middle; ring
  omega

private theorem middle_le (size : l+a+b+r = m) : TriangleData.middle l a b r ≤ peak m := by
  unfold TriangleData.middle peak
  rw [show m+2 = (1+(l+a))+(1+(b+r)) by omega]
  exact product_bound _ _

private theorem first_bound (ha : 1 ≤ a) (hb : 1 ≤ b) :
    total m l a b r + a*b ≤ TriangleData.middle l a b r + tail (coarse m a b) (m/2-1) := by
  have u := ordinary (m := m) (l := l) (r := r) ha hb
  have v := tail_mono (step_le m l a b r) (m/2-1)
  change TriangleData.step m l a b r 1 + tail (TriangleData.step m l a b r) (m/2-1) + a*b ≤ _
  omega

private theorem outside (size : l+a+b+r = m) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (large : radius m ≤ a*b) : total m l a b r + 3*m ≤ price m := by
  have u := first_bound (m := m) (l := l) (r := r) ha hb
  have v := tail_mono (coarse_le m a b) (m/2-1)
  have w := middle_le size
  unfold radius at large
  omega

private theorem position_ok (size : l+a+b+r = m) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (pass : position m a b (tail (coarse m a b) (m/2-1)) l = true) :
    total m l a b r + 3*m ≤ price m + ticket l a b r := by
  simp only [position,show m-a-b-l = r by omega,Bool.or_eq_true,decide_eq_true_eq] at pass
  rcases pass with h|h
  · have u := first_bound (m := m) (l := l) (r := r) ha hb
    omega
  · exact h

private theorem gaps_ok (size : l+a+b+r = m) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (pass : gaps m a b = true) :
    total m l a b r + 3*m ≤ price m + ticket l a b r := by
  simp only [gaps,Bool.or_eq_true,decide_eq_true_eq] at pass
  rcases pass with h|h
  · have u := first_bound (m := m) (l := l) (r := r) ha hb
    have v := middle_le size
    omega
  · exact position_ok size ha hb (each_at (i := l) h (by omega))

theorem numerical (lo : 21 ≤ m) (hi : m ≤ 50) (size : l+a+b+r = m)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    total m l a b r + 3*m ≤ price m + ticket l a b r := by
  by_cases large : radius m ≤ a*b
  · exact (outside size ha hb large).trans (Nat.le_add_right ..)
  have smallA : a ≤ a*b := by simpa using Nat.mul_le_mul_left a hb
  have smallB : b ≤ radius m / a := by
    rw [Nat.le_div_iff_mul_le ha, mul_comm b a]
    omega
  have u := board_pass lo hi
  unfold test at u
  have v := each_at (i := a-1) u (by omega)
  simp only [show a-1+1 = a by omega] at v
  have w := each_at (i := b-1) v (by omega)
  simp only [show b-1+1 = b by omega] at w
  exact gaps_ok size ha hb w

private theorem cost_eq (lx : x-1 = (l : ℤ)) (ga : y-x = (a : ℤ))
    (gb : z-y = (b : ℤ)) (rz : ↑(m+1 : ℕ)-z = (r : ℤ)) :
    TriangleGrid.cost (m+1) d x y z = TriangleData.step m l a b r d := by
  have gc : z-x = ↑(a+b : ℕ) := by omega
  have xl : (x-1).toNat = l := by omega
  have yl : (y-1).toNat = l+a := by omega
  have yr : (↑(m+1 : ℕ)-y).toNat = b+r := by omega
  have zr : (↑(m+1 : ℕ)-z).toNat = r := by omega
  have ad : (a : ℤ) = d ↔ a = d := by omega
  have bd : (b : ℤ) = d ↔ b = d := by omega
  have cd : (↑(a+b : ℕ) : ℤ) = d ↔ a+b = d := by omega
  simp only [TriangleGrid.cost,TriangleGrid.bound,TriangleGrid.J,Nat.add_sub_cancel,
    TriangleData.step,TriangleData.grid,xl,yl,yr,zr,ga,gb,gc,Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero,
    ad,bd,cd]

private theorem sum_eq (lo : 21 ≤ m) (lx : x-1 = (l : ℤ)) (ga : y-x = (a : ℤ))
    (gb : z-y = (b : ℤ)) (rz : ↑(m+1 : ℕ)-z = (r : ℤ)) :
    (∑ d ∈ Icc 1 (m/2), TriangleGrid.cost (m+1) d x y z) = total m l a b r := by
  have h := tail_eq (TriangleData.step m l a b r) (m/2-1)
  rw [show m/2-1+1 = m/2 by omega] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl (fun d _ => cost_eq (d := d) lx ga gb rz)

private theorem select_pair (lo : 21 ≤ m) (lx : x-1 = (l : ℤ)) (ga : y-x = (a : ℤ))
    (gb : z-y = (b : ℤ)) (rz : ↑(m+1 : ℕ)-z = (r : ℤ)) :
    ∃ u v : ℤ, ((u = x ∧ v = y) ∨ (u = y ∧ v = z)) ∧
      ticket l a b r ≤ min (TriangleAbsent.longCount (m+1) u v)
        (m+1-5-PairRay.exceptionCost (v-u).natAbs) := by
  unfold ticket
  by_cases left : a = 2 ∧ 2 ≤ b+r
  · rw [ite_eq_left left]
    refine ⟨x,y,.inl ⟨rfl,rfl⟩,le_min ?_ ?_⟩
    · unfold TriangleAbsent.longCount TriangleAbsent.cuts
      omega
    · rw [ga,Int.natAbs_natCast,left.1,PairDiscard.prime_cost Nat.prime_two]
      omega
  rw [ite_eq_right left]
  by_cases right : b = 2 ∧ 2 ≤ l+a
  · rw [ite_eq_left right]
    refine ⟨y,z,.inr ⟨rfl,rfl⟩,le_min ?_ ?_⟩
    · unfold TriangleAbsent.longCount TriangleAbsent.cuts
      rw [ite_eq_left (show 1 ≤ (y-1).toNat by omega),ite_eq_left (show 2 ≤ (y-1).toNat by omega)]
      omega
    · rw [gb,Int.natAbs_natCast,right.1,PairDiscard.prime_cost Nat.prime_two]
      omega
  rw [ite_eq_right right]
  exact ⟨x,y,.inl ⟨rfl,rfl⟩,Nat.zero_le _⟩

/-- Both tests for arbitrary ordered vertices on boards 22 through 51. -/
theorem checked_of_order (lo : 21 ≤ m) (hi : m ≤ 50) (hx : 1 ≤ x)
    (hxy : x < y) (hyz : y < z) (hz : z ≤ ↑(m+1 : ℕ)) :
    ∃ u v : ℤ, ((u = x ∧ v = y) ∨ (u = y ∧ v = z)) ∧
      (∑ d ∈ Icc 1 (m/2), TriangleGrid.cost (m+1) d x y z) + 3*m ≤
        szabo (m+1) + min (TriangleAbsent.longCount (m+1) u v)
          (m+1-5-PairRay.exceptionCost (v-u).natAbs) := by
  let l := (x-1).toNat
  let a := (y-x).toNat
  let b := (z-y).toNat
  let r := (↑(m+1 : ℕ)-z).toNat
  have lx : x-1 = (l : ℤ) := by omega
  have ga : y-x = (a : ℤ) := by omega
  have gb : z-y = (b : ℤ) := by omega
  have rz : ↑(m+1 : ℕ)-z = (r : ℤ) := by omega
  have size : l+a+b+r = m := by omega
  obtain ⟨u,v,hpair,limit⟩ := select_pair lo lx ga gb rz
  refine ⟨u,v,hpair,?_⟩
  rw [sum_eq lo lx ga gb rz,TriangleCost.target]
  exact (numerical lo hi size (by omega) (by omega)).trans (Nat.add_le_add_left limit _)

/-- Specialization for an actual triangle of two-point members. -/
theorem checked (ht : PairShape.Triangle F (m+1) x y z) (lo : 21 ≤ m) (hi : m ≤ 50) :
    ∃ u v : ℤ, ((u = x ∧ v = y) ∨ (u = y ∧ v = z)) ∧
      (∑ d ∈ Icc 1 (m/2), TriangleGrid.cost (m+1) d x y z) + 3*m ≤
        szabo (m+1) + min (TriangleAbsent.longCount (m+1) u v)
          (m+1-5-PairRay.exceptionCost (v-u).natAbs) :=
  checked_of_order lo hi (mem_board.mp ht.x_mem).1 ht.lt_xy ht.lt_yz (mem_board.mp ht.z_mem).2

end
end Conjectures.Erdos272.Middle.TriangleCheck
