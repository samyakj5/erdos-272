module

public import Conjectures.Erdos272.DescentLowerBand

/-! Checking finite collections of height bands with a common regular estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Dominant
open ReserveGrid
variable {A R U h n D N s i : ℕ} {fee : ℕ → ℕ}

structure Slab where
  u : ℕ
  k : ℕ
  r : ℕ
  p : ℕ
  q : ℕ
  t : ℕ
  j : ℕ
  a : ℕ

abbrev Slab.OK (z : Slab) (fee : ℕ → ℕ) (N s i : ℕ) : Prop :=
  (z.r+1)*10000 ≤ i*N ∧ 10*(z.p+z.q) ≤ i*z.r ∧ (z.a+z.u)*N+15000 ≤ 10000*N ∧
  ((z.k = 0 ∧ 20000 ≤ 3*i) ∨ 10000*N+(z.k+1)*10000 ≤ (z.k+1)*i*N) ∧
  ((z.j ≤ 1500 ∧ z.p+2*z.j = 3000 ∧ z.p*832+z.j^2+2*s ≤ 1000*z.t) ∨
    (z.p = 0 ∧ 1000000+2*s ≤ 1000*z.t)) ∧
  LowerValid N z.p z.q z.t z.u (fee z.k) z.a

def slabs (fee : ℕ → ℕ) (N s i : ℕ) : List Slab → Bool
  | [] => decide (7500 ≤ i)
  | z::zs => decide (z.OK fee N s i) && slabs fee N s z.u zs

theorem slope {r a b : ℕ} (hN : 0 < N) (hn : N ≤ n) (he : a*N+r ≤ b*N) :
    a*n+r ≤ b*n := by
  have h1 := Nat.mul_le_mul_right n he
  have h2 := Nat.mul_le_mul_right r hn
  apply Nat.le_of_mul_le_mul_left _ hN
  linarith only [h1,h2]

theorem height_step {k : ℕ} (hn0 : 0 < N) (hn : N ≤ n) (hh : i*n < 10000*h)
    (hh' : 1 < h) (hk : 10000*N+(k+1)*10000 ≤ (k+1)*i*N) :
    (n-1)/(h-1) ≤ k := by
  have h1 := slope hn0 hn hk
  have h2 := Nat.mul_lt_mul_of_pos_left hh (Nat.succ_pos k)
  have h3 := congrArg (fun x => (k+1)*x) (Nat.sub_add_cancel hh'.le)
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < h-1)]
  linarith only [h1,h2,h3,Nat.sub_le n 1]

theorem height_gap {a u : ℕ} (hn0 : 0 < N) (hn : N ≤ n)
    (hu : 10000*h ≤ u*n) (ha : (a+u)*N+15000 ≤ 10000*N) :
    a^2*n^2 ≤ 2*10000^2*((n-1-h).choose 2+1) := by
  have h1 := slope hn0 hn ha
  rw [add_mul] at h1
  apply half_gap
  rw [mul_assoc]
  omega

theorem height_row {b r : ℕ} (hn : N ≤ n) (hh : i*n < 10000*h)
    (hx : (r+1)*10000 ≤ i*N) (hb : 10*b ≤ i*r) :
    b*n ≤ 1000*h*(h-2) := by
  have h1 := Nat.mul_le_mul_left i hn
  have h2 : r ≤ h-2 := by omega
  have h3 := Nat.mul_le_mul_right r hh.le
  have h4 := Nat.mul_le_mul_right n hb
  exact (show b*n ≤ 1000*h*r by linarith only [h3,h4]).trans (Nat.mul_le_mul_left _ h2)

theorem slabs_sound {zs : List Slab} (hn0 : 0 < N) (hn : N ≤ n)
    (hl : 4*h < 3*n) (hh' : 1 < h)
    (hA : 4000*A + 1000*D ≤ 1664*n^2)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hU : LowerRows n h D U s)
    (hp : ∀ k : ℕ, (n-1)/(h-1) ≤ k → 20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + fee k)
    (hp' : 2*n ≤ 3*h → 20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + fee 0)
    (hh : i*n < 10000*h) (hz : slabs fee N s i zs = true) :
    A+R+U+h ≤ n.choose 2 + 1 + (n-1)/4 := by
  induction zs generalizing i with
  | nil =>
    have hi : 7500 ≤ i := of_decide_eq_true hz
    have := Nat.mul_le_mul_right n hi
    omega
  | cons z zs ih =>
    rw [slabs,Bool.and_eq_true] at hz
    have hr := of_decide_eq_true hz.1
    obtain ⟨hx,hb,ha,hk,ht,hc⟩ := hr
    by_cases hu : 10000*h ≤ z.u*n
    · have hW : 20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + fee z.k := by
        rcases hk with ⟨h0,hg⟩|he
        · rw [h0]
          apply hp'
          have := Nat.mul_le_mul_right n hg
          rw [mul_assoc] at this
          omega
        exact hp z.k (height_step hn0 hn hh hh' he)
      exact lower_band hn0 hn hc hu hR hW
        (hU.price hA (height_row hn hh hx hb) ht) (height_gap hn0 hn hu ha)
    exact ih (lt_of_not_ge hu) hz.2

end Dominant
end
end Conjectures.Erdos272
