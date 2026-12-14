module

public import Conjectures.Erdos272.HazelBand
public import Conjectures.Erdos272.DenseSeventy
public import Conjectures.Erdos272.Ramp23Plus
public import Conjectures.Erdos272.AcornBridge

/-! Checking finite collections of height bands with a common regular estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Birch
open Hazel
open Grove
open Oak
open Dominant
open ReserveGrid
variable {A R U h n D N s i x top c m : ℕ} {fee : ℕ → ℕ}

def flat (k : ℕ) := 2070*k
def plus (k : ℕ) := 2070*k + 5954

abbrev heavyOK (z : Slab) (fee : ℕ → ℕ) (c x N s i : ℕ) : Prop :=
  (z.r+1)*10000 ≤ i*N ∧ 10*(z.p+z.q) ≤ i*z.r ∧ (z.a+z.u)*N+15000 ≤ 10000*N ∧
  ((z.k = 0 ∧ 20000 ≤ 3*i) ∨ 10000*N+(z.k+1)*10000 ≤ (z.k+1)*i*N) ∧
  ((z.j ≤ 1500 ∧ z.p+2*z.j = 3000 ∧ z.p*c+z.j^2+2*s ≤ 1000*z.t) ∨
    (z.p = 0 ∧ 1000000+2*s ≤ 1000*z.t)) ∧
  Check23 c x N z.p z.q z.t 34 (fee z.k) z.a

def heavySlabs (c top : ℕ) (fee : ℕ → ℕ) (x N s i : ℕ) : List Slab → Bool
  | [] => decide (top ≤ i)
  | z::zs => decide (heavyOK z fee c x N s i) && heavySlabs c top fee x N s z.u zs

theorem heavy_slabs_sound {zs : List Slab} (hn0 : 0 < N) (hn : N ≤ n) (hMax : n ≤ 574)
    (hl : 10000*h ≤ top*n) (hh' : 1 < h)
    (hA : 4000*A + 1000*D ≤ 2*c*n^2)
    (hm : 10000*m ≤ 34*n)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hU : LowerRows n h D U s)
    (hp : ∀ k : ℕ, (n-1)/(h-1) ≤ k → Heavy23 c n A R x (fee k))
    (hp' : 2*n ≤ 3*h → Heavy23 c n A R x (fee 0))
    (hh : i*n < 10000*h) (hz : heavySlabs c top fee x N s i zs = true) :
    A+R+U+m ≤ n.choose 2 + 1 + (n-1)/4 := by
  induction zs generalizing i with
  | nil =>
    have hi : top ≤ i := of_decide_eq_true hz
    have := Nat.mul_le_mul_right n hi
    omega
  | cons z zs ih =>
    rw [heavySlabs,Bool.and_eq_true] at hz
    have hr := of_decide_eq_true hz.1
    obtain ⟨hx,hb,ha,hk,ht,hc⟩ := hr
    by_cases hu : 10000*h ≤ z.u*n
    · have hW : Heavy23 c n A R x (fee z.k) := by
        rcases hk with ⟨h0,hg⟩|he
        · rw [h0]
          apply hp'
          have := Nat.mul_le_mul_right n hg
          rw [mul_assoc] at this
          omega
        exact hp z.k (height_step hn0 hn hh hh' he)
      exact step23 hn0 hn hMax hc hm hR hW
        (price hU hA (height_row hn hh hx hb) ht) (height_gap hn0 hn hu ha)
    exact ih (lt_of_not_ge hu) hz.2

end Birch
end
end Conjectures.Erdos272
