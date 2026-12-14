module

public import Conjectures.Erdos272.AcornTwice
public import Conjectures.Erdos272.AcornList

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q : ℕ} {S T : Block} {G A : Family} {a : ℤ}

abbrev EndCredit (N s i b t : ℕ) : Prop :=
  LowerCheck N (10000*(1000000+4*s)) (10000000*t)
    (2000*b*(10000-i)) 0 (20000000*b)

theorem end_credit {t r : ℕ} (hn0 : 0 < N) (hn : N ≤ n) (l : Data n h A G a)
    (hs : PairRay.Descent.total n * 1000000 ≤ s*n^2)
    (hh : 5 ≤ h) (hl : n+6 < 2*h) (hu : h ≤ n)
    (hi : i*n < 10000*h) (hx : (r+2)*10000 ≤ i*N) (hb : 10*b ≤ 2*i*r)
    (he : EndCredit N s i b t) : 2*b*G.card ≤ t*n^2 := by
  have hv := lower_check hn0 hn he
  have hN : 0 < n := by omega
  have h1 := Nat.mul_le_mul_left i hn
  have hr : r ≤ h-3 := by omega
  have h2 : b*n ≤ 2000*h*r := by
    linarith only [Nat.mul_le_mul_right n hb,Nat.mul_le_mul_right r hi.le]
  have h3 := near_one l hh hl hu
  refine priced_twice l hN (by omega) hs (h2.trans (Nat.mul_le_mul_left _ hr)) ?_
  have h4 : 10000*(near G 1).card ≤ 2*(10000-i)*n + 20000 := by
    have hb := Nat.mul_le_mul_right n (show 10000 ≤ 10000-i+i by omega)
    rw [add_mul] at hb
    linarith only [hi,hb,h3,Nat.sub_add_cancel hu]
  linarith only [Nat.mul_le_mul_left b h4,hv]

abbrev end_ok (z : Slab) (N s i : ℕ) : Prop :=
  (z.r+2)*10000 ≤ i*N ∧ 10*z.q ≤ 2*i*z.r ∧ (z.a+z.u)*N+15000 ≤ 10000*N ∧
  ((z.k = 0 ∧ 20000 ≤ 3*i) ∨ 10000*N+(z.k+1)*10000 ≤ (z.k+1)*i*N) ∧
  EndCredit N s i z.q z.t ∧ LowerValid N 0 z.q z.t z.u (fineTotal z.k) z.a

def end_slabs (N s i : ℕ) : List Slab → Bool
  | [] => decide (7500 ≤ i)
  | z::zs => decide (end_ok z N s i) && end_slabs N s z.u zs

theorem top_sound {zs : List Slab} (hn0 : 0 < N) (hn : N ≤ n) (l : Data n h A G a)
    (hs : PairRay.Descent.total n * 1000000 ≤ s*n^2)
    (hh' : 5 ≤ h) (hl' : n+6 < 2*h) (hl : 4*h < 3*n)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hp : ∀ k : ℕ, (n-1)/(h-1) ≤ k → 20*R+21*Q ≤ 20*(n-1).choose 2 + 11*n + fineTotal k)
    (hp' : 2*n ≤ 3*h → 20*R+21*Q ≤ 20*(n-1).choose 2 + 11*n + fineTotal 0)
    (hh : i*n < 10000*h) (hz : end_slabs N s i zs = true) :
    Q+R+G.card+h ≤ n.choose 2 + 1 + (n-1)/4 := by
  induction zs generalizing i with
  | nil =>
    have hi : 7500 ≤ i := of_decide_eq_true hz
    have := Nat.mul_le_mul_right n hi
    omega
  | cons z zs ih =>
    rw [end_slabs,Bool.and_eq_true] at hz
    obtain ⟨hx,hb,ha,hk,ht,hc⟩ := of_decide_eq_true hz.1
    by_cases hu : 10000*h ≤ z.u*n
    · have hW : 20*R+21*Q ≤ 20*(n-1).choose 2 + 11*n + fineTotal z.k := by
        rcases hk with ⟨h0,hg⟩|he
        · rw [h0]
          apply hp'
          have := Nat.mul_le_mul_right n hg
          rw [mul_assoc] at this
          omega
        exact hp z.k (height_step hn0 hn hh (by omega) he)
      have he := end_credit hn0 hn l hs hh' hl' (by omega) hh hx hb ht
      exact lower_band hn0 hn hc hu hR hW (by simpa using he) (height_gap hn0 hn hu ha)
    exact ih (lt_of_not_ge hu) hz.2

end WorstPoint
end
end Conjectures.Erdos272

