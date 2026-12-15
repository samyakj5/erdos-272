module

public import LeanNext.SmallBridgeRoot

/-! Once the exterior is shorter than a chosen prefix, the part
of the ordinary degree sum beyond that prefix costs a fraction of
the deficit. The exterior contribution cancels in that comparison. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeTail
open Finset Holes
open scoped Classical BigOperators
noncomputable section

variable {n L J q t d D o H M U E : ℕ} {A : Family} {a : ℤ}

private theorem per (small : o ≤ L*q) (top : t ≤ J-q)
    (room : t = 0 ∨ L*(t+q) ≤ d+o) :
    (L*J-o)*t ≤ (J-q)*d := by
  rcases room with h|h
  · simp [h]
  by_cases low : q ≤ J
  · have bound := Nat.mul_le_mul_left (L*q-o) top
    have sh := small.trans (Nat.mul_le_mul_left L low)
    have eq := Nat.sub_add_cancel low
    have e1 := Nat.sub_add_cancel small
    have e2 := Nat.sub_add_cancel sh
    have size := Nat.mul_le_mul_left (J-q) h
    nlinarith only [size,bound,congrArg (fun z => z*t) e2,
      congrArg (fun z => z*t) e1,congrArg (fun z => z*(J-q)) e1,
      congrArg (fun z => z*t*L) eq]
  have zero : t = 0 := by omega
  simp [zero]

set_option maxHeartbeats 1600000 in
private theorem totals (space : 4*H+o*(2*n-o) ≤ D) (ex : o ≤ n)
    (positive : o < M) (low : D+2*M*M ≤ 2*M*n)
    (inside : (M-o)*U ≤ t*(2*H)) (outside : E ≤ t*o) :
    2*M*(U+E) ≤ t*D := by
  let v := M-o
  have left : v+o = M := Nat.sub_add_cancel positive.le
  have right : 2*n-o+o = 2*n := by omega
  have ext := Nat.mul_le_mul_left v outside
  have cut := Nat.mul_le_mul_left t space
  have bound : 2*v*(U+E)+2*t*o*n ≤ t*D+2*t*o*M := by
    change v*U ≤ _ at inside
    nlinarith only [inside,ext,cut,congrArg (fun z => z*t*o) left,
      congrArg (fun z => z*t*o) right,Nat.zero_le (t*o*o)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v by omega)
  nlinarith only [Nat.mul_le_mul_left M bound,Nat.mul_le_mul_left (t*o) low,
    congrArg (fun z => z*t*D) left]

def tail (n L q J : ℕ) (A : Family) :=
  ∑ i ∈ range (J-q), (Holes.allowed n A (L*(i+1+q))).card

theorem price (h : Atlas n A a) (lp : 0 < L)
    (small : (exterior n A).card ≤ L*q) (pos : (exterior n A).card < L*J)
    (low : deficit n A + 2*(L*J)*(L*J) ≤ 2*(L*J)*n) :
    2*(L*J)*tail n L q J A ≤ (J-q)*deficit n A := by
  let hits (x : ℤ) := ∑ i ∈ range (J-q),
    if L*(i+1+q) ≤ (away n A x).card then 1 else (0:ℕ)
  have top (x : ℤ) : hits x ≤ J-q := by
    unfold hits
    rw [sum_boole,Nat.cast_id]
    exact (card_filter_le ..).trans_eq (card_range _)
  have hi (x : ℤ) (_ : x ∈ region A) :
      (L*J-(exterior n A).card)*hits x ≤ (J-q)*(degreeSet A x).card := by
    apply per small (top x)
    have subset : (range (J-q)).filter (fun i => L*(i+1+q) ≤ (away n A x).card) ⊆
        range ((away n A x).card/L-q) := by
      intro i hi
      have hq : i+1+q ≤ (away n A x).card/L :=
        (Nat.le_div_iff_mul_le lp).mpr (by rw [mul_comm]; exact (mem_filter.mp hi).2)
      exact mem_range.mpr (by omega)
    have hh : hits x ≤ (away n A x).card/L-q := by
      unfold hits
      rw [sum_boole,Nat.cast_id]
      exact (card_le_card subset).trans_eq (card_range _)
    by_cases none : hits x = 0
    · exact .inl none
    exact .inr ((Nat.mul_le_mul_left L (show hits x+q ≤ (away n A x).card/L by omega)).trans
      ((Nat.mul_div_le ..).trans (Holes.miss n A x)))
  have inCost := sum_le_sum hi
  rw [← mul_sum,← mul_sum] at inCost
  have outCost := sum_le_sum (s := exterior n A) (fun x _ => top x)
  rw [sum_const,smul_eq_mul,mul_comm] at outCost
  have split : tail n L q J A = ∑ x ∈ board n, hits x := by
    unfold hits
    rw [sum_comm (s := board n)]
    simp [tail,Holes.allowed]
  rw [split,← sum_sdiff h.sub,add_comm]
  exact totals h.space (by have := h.cut; omega) pos low
    (inCost.trans (Nat.mul_le_mul_left _ (degree_sum A))) outCost

end
end Conjectures.Erdos272.Middle.SmallBridgeTail
