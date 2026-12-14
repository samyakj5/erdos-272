module

public import Conjectures.Erdos272.RayErrorsHarmonic
public import Conjectures.Erdos272.RowBudget
public import Conjectures.Erdos272.Primitive

/-! Exception costs for the marked pair and the incident rays at a single point. -/

@[expose] public section
namespace Conjectures.Erdos272.PairRay
open Finset
noncomputable section
open scoped BigOperators

variable {n d : ℕ} {x y : ℤ}

open RayErrors

theorem line_multiples (hx : x ∈ board n) (hd : 0 < d) :
    (((board n).erase x).filter (fun y => d ∣ (y-x).natAbs)).card ≤ n/d := by
  obtain ⟨hl,hr⟩ := mem_board.mp hx
  have h := mults_le' (l := x.toNat) (r := n-x.toNat) hd
  rw [Nat.add_sub_of_le (by omega)] at h
  apply le_trans _ h
  apply card_le_card_of_injOn (fun y : ℤ => y-x)
  · intro y hy
    obtain ⟨hy,hm⟩ := mem_filter.mp hy
    obtain ⟨hn,hy'⟩ := mem_erase.mp hy
    obtain ⟨ha,hb⟩ := mem_board.mp hy'
    refine mem_filter.mpr ⟨mem_marks.mpr ?_,Int.natCast_dvd.mpr hm⟩
    dsimp only
    exact ⟨by omega, by omega, by omega⟩
  · intro y _ z _ h
    exact sub_left_inj.mp h

theorem line_cost (hx : x ∈ board n) :
    ∑ y ∈ (board n).erase x, exceptionCost (y-x).natAbs ≤
      ∑ d ∈ Icc 1 n, charge d * (n/d) := by
  have ht (y : ℤ) (hy : y ∈ (board n).erase x) :
      exceptionCost (y-x).natAbs =
        ∑ d ∈ Icc 1 n, if d ∣ (y-x).natAbs then charge d else 0 := by
    obtain ⟨hn,hy'⟩ := mem_erase.mp hy
    obtain ⟨ha,hb⟩ := mem_board.mp hy'
    obtain ⟨hc,hd⟩ := mem_board.mp hx
    have hv : (y-x).natAbs.divisors = (Icc 1 n).filter (fun d => d ∣ (y-x).natAbs) := by
      ext d
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      constructor
      · rintro ⟨h,h0⟩
        have hu := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨h,h0⟩)
        exact ⟨⟨hu,(Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h).trans (by omega)⟩,h⟩
      · rintro ⟨_,h⟩
        exact ⟨h,by omega⟩
    rw [exceptionCost,hv,sum_filter]
    rfl
  rw [sum_congr rfl ht,sum_comm]
  apply sum_le_sum
  intro d hd
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (line_multiples hx (mem_Icc.mp hd).1)

/-- All n≥5000 admit a total error allowance of 0.0065 n² at each point. -/
theorem budget5000 {n : ℕ} (hn : 5000 ≤ n) :
    ErrorBudget n exceptionCost (65*n^2/10000) where
  ray := fun hf hx hy hn => exceptional hf hx hy hn
  point := fun _ hx => (line_cost hx).trans (harmonic hn)

theorem on_board5000 {n : ℕ} (hn : 5000 ≤ n) (hx : x ∈ board n) (hy : y ∈ board n) :
    exceptionCost (y-x).natAbs ≤ 69*n/1000 := by
  have h := exceptionCost_bound (g := (y-x).natAbs)
  obtain ⟨ha,hb⟩ := mem_board.mp hx
  obtain ⟨hc,hd⟩ := mem_board.mp hy
  have : max 5000 (y-x).natAbs ≤ n := by omega
  omega

end
end Conjectures.Erdos272.PairRay
