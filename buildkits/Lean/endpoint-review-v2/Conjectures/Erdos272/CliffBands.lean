module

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
def digit (p t : ℕ) := (p/(unit^(t-2)))%unit

def verify (N M K p : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => decide (digit p (i+2) = 0 ∨ toll M K (i+2) M*unit ≤ (i+2)*digit p (i+2)*N^2) &&
      verify N M K p i

def fits (b : ShortBound.Mid.Policy) (K : ℕ) :=
  verify b.N b.M K b.pt (min 8 ((K+1)/3)-1) = true

theorem verify_le {K : ℕ} (h : verify N M K p i = true) (ht : 2 ≤ t) (hu : t ≤ i+1) (hd : digit p t ≠ 0) :
    toll M K t M*unit ≤ t*digit p t*N^2 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : t=i+2
    · subst t; exact h.1.resolve_left hd
    exact ih h.2 (by omega)

theorem fits.usable {K : ℕ} {b : ShortBound.Mid.Policy}
    (h : fits b K) (hn : b.N ≤ n) (hm : n ≤ b.M) (hk : k ≤ K)
    (ht : 2 ≤ t) (hu : t ≤ 8) (hr : 3*t ≤ k+1) (hd : digit b.pt t ≠ 0) :
    Budget n k t (digit b.pt t) :=
  budget hn hm hk (verify_le h ht (by omega) hd)

end PairRay.Cliff

end
end Conjectures.Erdos272
