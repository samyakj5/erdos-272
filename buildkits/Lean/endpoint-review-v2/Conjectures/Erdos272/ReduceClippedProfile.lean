module

public import Conjectures.Erdos272.ReduceClippedFactors

/-! Evaluation on a list of lower bounds for successive prime powers. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

namespace ClipCalc

variable {L K j i k w A C m V W : ℕ}

abbrev Profile := List (ℕ × ℕ)

inductive Represents : Profile → ℕ → Prop
  | one : Represents [] 1
  | cons {p K e m : ℕ} {s : Profile} (hp : p.Prime) (hn : ¬ p ∣ m) (hK : 2 ≤ K)
      (hk : K ≤ p) (hr : Represents s m) : Represents ((K,e)::s) (p^e*m)

def totalTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => totalTo f k + f k

theorem totalTo_eq (f : ℕ → ℕ) (e : ℕ) : totalTo f e = ∑ i ∈ range e, f i := by
  induction e with
  | zero => simp [totalTo]
  | succ k ih => rw [totalTo,ih,sum_range_succ]

def evaluate (t L : ℕ) : Profile → ℕ → ℕ → ℕ → ℕ
  | [], A, V, C => stepFee t L A V C
  | (K,e)::s, A, V, C =>
      evaluate t L s A V (C*K^e) +
      totalTo (fun i => evaluate t L s (A+1) (V*(K^i*(K-1))) (C*K^(e-(i+1)))) e

theorem Represents.cost {s : Profile} (h : Represents s m) (hC : 0 < C) :
    total t L A V C m ≤ evaluate t L s A V C := by
  induction h generalizing A V C with
  | one => simp [total,evaluate]
  | cons hp hn hK hk _ ih =>
    rw [evaluate,totalTo_eq]
    apply (step hp hn hK hk hC).trans
    exact Nat.add_le_add (ih (by positivity)) (sum_le_sum (fun _ _ => ih (by positivity)))

theorem Represents.bound {s : Profile} {L' : ℕ} (h : Represents s m) (hl : L' ≤ L) :
    clippedFee t L' m ≤ evaluate t L s 0 1 1 := by
  apply le_trans _ (h.cost (by decide : 0 < 1))
  simp only [clippedFee,total,zero_add,one_mul]
  apply sum_le_sum
  intro u hu
  exact fee_mono hl le_rfl le_rfl
    (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hu))
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2))


end ClipCalc

end PairRay


end
end Conjectures.Erdos272
