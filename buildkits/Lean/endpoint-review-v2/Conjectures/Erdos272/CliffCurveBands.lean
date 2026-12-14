module

public import Conjectures.Erdos272.CliffCurve
public import Conjectures.Erdos272.CliffBands
public import Conjectures.Erdos272.CliffDebt

/-! Store the independent rates for the several thresholds in one numerical policy. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Cliff
open scoped Classical
open Rank (early rank)
variable {n m N M k t p q i j v d e g r s a b : ℕ}
variable {F G : Family} {S T U V B C : Block} {x y z w : ℤ}

open ShortBound

def onCurve (N M K p : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => decide (digit p (i+2) = 0 ∨ min (toll M K (i+2) M) (sweep M K (i+2) ((M-1)/20))*unit ≤ (i+2)*digit p (i+2)*N^2) &&
      onCurve N M K p i

def curveFits (b : ShortBound.Mid.Policy) (K : ℕ) :=
  onCurve b.N b.M K b.pt (min 8 ((K+1)/3)-1) = true

theorem onCurve_le {K : ℕ} (h : onCurve N M K p i = true) (ht : 2 ≤ t) (hu : t ≤ i+1) (hd : digit p t ≠ 0) :
    min (toll M K t M) (sweep M K t ((M-1)/20))*unit ≤ t*digit p t*N^2 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [onCurve,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : t=i+2
    · subst t; exact h.1.resolve_left hd
    exact ih h.2 (by omega)

theorem curveFits.usable {K : ℕ} {b : ShortBound.Mid.Policy}
    (h : curveFits b K) (hn : b.N ≤ n) (hm : n ≤ b.M) (hk : k ≤ K)
    (ht : 2 ≤ t) (hu : t ≤ 8) (hr : 3*t ≤ k+1) (hd : digit b.pt t ≠ 0) :
    Budget n k t (digit b.pt t) := by
  have he := onCurve_le h ht (by omega) hd
  rw [min_mul_of_nonneg _ _ (Nat.zero_le _)] at he
  rcases min_le_iff.mp he with h₁|h₂
  · exact budget hn hm hk h₁
  exact restricted hn hm hk h₂

end PairRay.Cliff

end
end Conjectures.Erdos272
