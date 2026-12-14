module

public import Conjectures.Erdos272.ReduceRegular24Sum

/-! Gain from a second witness of size at least 24. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace WorstPoint

variable {x y z a c u : ℤ} {d e k L M r v w n j i m : ℕ} {S T B Y : Block} {F G : Family}

def checkGains (k c N : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 =>
      let n := N+j
      decide (1000*regularCap n k + c*n ≤ 1656*n^2) && checkGains k c N j

theorem gain_sound {j k c N n : ℕ} (hc : checkGains k c N j = true)
    (hn : N ≤ n) (hu : n < N+j) :
    1000*regularCap n k + c*n ≤ 1656*n^2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [checkGains,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le (by omega : n ≤ N+j) with he|he
    · subst n
      exact of_decide_eq_true hc.1
    exact ih hc.2 he

theorem Second.regular_gain {N j P : ℕ} (w : Witness F n c B) (r : Second F c u Y)
    (hc : checkGains k P N j = true) (hn : N ≤ n) (hu : n < N+j)
    (ht : 2 ≤ k) (hh : k ≤ Y.card) (hk : Y.card ≤ B.card) :
    4000*(regular F).card + 1000*Holes.deficit n (ordinary F) + P*n ≤ 1656*n^2 := by
  have hs := r.regular_cap w ht hh hk
  have hv := gain_sound hc hn hu
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem gains24 : checkGains 24 71000 2200 800 = true := by decide +kernel

theorem Second.regular24 (w : Witness F n c B) (r : Second F c u Y)
    (hn : 2200 ≤ n) (hu : n < 3000) (hh : 24 ≤ Y.card) (hk : Y.card ≤ B.card) :
    4000*(regular F).card + 1000*Holes.deficit n (ordinary F) + 71000*n ≤ 1656*n^2 :=
  r.regular_gain w gains24 hn hu (by decide) hh hk


end WorstPoint


end
end Conjectures.Erdos272
