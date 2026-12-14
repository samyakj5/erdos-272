module

public import Conjectures.Erdos272.GroveList
public import Conjectures.Erdos272.GirthBoth
public import Conjectures.Erdos272.GirthLower
public import Conjectures.Erdos272.CoprimeBoth
public import Conjectures.Erdos272.AcornTwice

/-! Checking finite collections of height bands with a common regular estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Girth
open Grove
open Oak
open Dominant
open ReserveGrid
variable {A R U h n D N s i x top c m : ℕ} {fee : ℕ → ℕ}

theorem heavy_three {O v : ℕ} (hN : n ≤ 1000) (hc : 501 ≤ c)
    (hA : 4000*A+1000*((n+1)^2-4*O) ≤ 2*c*n^2)
    (hw : 20*R+21*A+3*O ≤ 20*(n-1).choose 2 + 11*n + v) : Oak.Heavy c n A R 3 v := by
  have h0 : 1002*n^2 ≤ 1000*(n+1)^2 := by nlinarith [Nat.mul_le_mul_left n hN]
  have h1 : (n+1)^2 ≤ ((n+1)^2-4*O)+4*O := by omega
  have h2 := Nat.mul_le_mul_right (n^2) (show 2*c ≤ 2*c-1002+1002 by omega)
  unfold Oak.Heavy
  linarith only [hA,h0,h1,h2,hw]


def highFee (k : ℕ) := planeTotal k + 7050

theorem plane_mono {j k : ℕ} (h : j ≤ k) : planeTotal j ≤ planeTotal k := by
  rw [planeTotal_eq,planeTotal_eq]; omega

abbrev heavyOK (z : Slab) (fee : ℕ → ℕ) (c x N s i : ℕ) : Prop :=
  (z.r+1)*10000 ≤ i*N ∧ 10*(z.p+z.q) ≤ i*z.r ∧ (z.a+z.u)*N+15000 ≤ 10000*N ∧
  ((z.k = 0 ∧ 20000 ≤ 3*i) ∨ 10000*N+(z.k+1)*10000 ≤ (z.k+1)*i*N) ∧
  ((z.j ≤ 1500 ∧ z.p+2*z.j = 3000 ∧ z.p*c+z.j^2+2*s ≤ 1000*z.t) ∨
    (z.p = 0 ∧ 1000000+2*s ≤ 1000*z.t)) ∧
  GoodBand c x N z.p z.q z.t 23 (fee z.k) z.a

def heavySlabs (c top : ℕ) (fee : ℕ → ℕ) (x N s i : ℕ) : List Slab → Bool
  | [] => decide (top ≤ i)
  | z::zs => decide (heavyOK z fee c x N s i) && heavySlabs c top fee x N s z.u zs

theorem heavy_slabs_sound {zs : List Slab} (hn0 : 0 < N) (hn : N ≤ n) (hMax : n ≤ 574)
    (hl : 10000*h ≤ top*n) (hh' : 1 < h)
    (hA : 4000*A + 1000*D ≤ 2*c*n^2)
    (hm : 10000*m ≤ 23*n)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hU : LowerRows n h D U s)
    (hp : ∀ k : ℕ, (n-1)/(h-1) ≤ k → Oak.Heavy c n A R x (fee k))
    (hp' : 2*n ≤ 3*h → Oak.Heavy c n A R x (fee 0))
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
    · have hW : Oak.Heavy c n A R x (fee z.k) := by
        rcases hk with ⟨h0,hg⟩|he
        · rw [h0]
          apply hp'
          have := Nat.mul_le_mul_right n hg
          rw [mul_assoc] at this
          omega
        exact hp z.k (height_step hn0 hn hh hh' he)
      exact step_band hn0 hn hMax hc hm hR hW
        (price hU hA (height_row hn hh hx hb) ht) (height_gap hn0 hn hu ha)
    exact ih (lt_of_not_ge hu) hz.2

end Girth

open scoped Classical
open ShortBound Holes CloseRows

namespace Girth
open Grove
open Oak
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q m : ℕ} {S T : Block} {G A : Family} {a : ℤ}

abbrev FinalCredit (N s i b t : ℕ) : Prop :=
  LowerCheck N (10000*(1000000+4*s)) (10000000*t)
    (1000*b*(10000-i)) 0 (10000000*b)

theorem final_credit {t r : ℕ} (hn0 : 0 < N) (hn : N ≤ n) (l : Data n h A G a)
    (hs : PairRay.Descent.total n * 1000000 ≤ s*n^2)
    (hh : 5 ≤ h) (hl : n+6 < 2*h) (hu : h ≤ n)
    (hi : i*n < 10000*h) (hx : (r+2)*10000 ≤ i*N) (hb : 10*b ≤ 2*i*r)
    (he : FinalCredit N s i b t) : 2*b*G.card ≤ t*n^2 := by
  have hv := lower_check hn0 hn he
  have hN : 0 < n := by omega
  have h1 := Nat.mul_le_mul_left i hn
  have hr : r ≤ h-3 := by omega
  have h2 : b*n ≤ 2000*h*r := by
    linarith only [Nat.mul_le_mul_right n hb,Nat.mul_le_mul_right r hi.le]
  have h3 := short_union l hh hl hu
  refine priced_twice l hN (by omega) hs (h2.trans (Nat.mul_le_mul_left _ hr)) ?_
  have h4 : 10000*(near G 1).card ≤ (10000-i)*n + 10000 := by
    have hb := Nat.mul_le_mul_right n (show 10000 ≤ 10000-i+i by omega)
    rw [add_mul] at hb
    linarith only [hi,hb,h3,Nat.sub_add_cancel hu]
  linarith only [Nat.mul_le_mul_left b h4,hv]

abbrev end_ok (z : Slab) (N s i : ℕ) : Prop :=
  (z.r+2)*10000 ≤ i*N ∧ 10*z.q ≤ 2*i*z.r ∧ (z.a+z.u)*N+15000 ≤ 10000*N ∧
  ((z.k = 0 ∧ 20000 ≤ 3*i) ∨ 10000*N+(z.k+1)*10000 ≤ (z.k+1)*i*N) ∧
  FinalCredit N s i z.q z.t ∧ GoodBand 835 0 N 0 z.q z.t 23 (planeTotal z.k) z.a

def end_slabs (N s i : ℕ) : List Slab → Bool
  | [] => decide (7500 ≤ i)
  | z::zs => decide (end_ok z N s i) && end_slabs N s z.u zs

theorem top_sound {zs : List Slab} (hn0 : 0 < N) (hn : N ≤ n) (hMax : n ≤ 574) (l : Data n h A G a)
    (hs : PairRay.Descent.total n * 1000000 ≤ s*n^2)
    (hh' : 5 ≤ h) (hl' : n+6 < 2*h) (hl : 4*h < 3*n)
    (hm : 10000*m ≤ 23*n)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hp : ∀ k : ℕ, (n-1)/(h-1) ≤ k → 20*R+21*Q ≤ 20*(n-1).choose 2 + 11*n + planeTotal k)
    (hp' : 2*n ≤ 3*h → 20*R+21*Q ≤ 20*(n-1).choose 2 + 11*n + planeTotal 0)
    (hh : i*n < 10000*h) (hz : end_slabs N s i zs = true) :
    Q+R+G.card+m ≤ n.choose 2 + 1 + (n-1)/4 := by
  induction zs generalizing i with
  | nil =>
    have hi : 7500 ≤ i := of_decide_eq_true hz
    have := Nat.mul_le_mul_right n hi
    omega
  | cons z zs ih =>
    rw [end_slabs,Bool.and_eq_true] at hz
    obtain ⟨hx,hb,ha,hk,ht,hc⟩ := of_decide_eq_true hz.1
    by_cases hu : 10000*h ≤ z.u*n
    · have hW : 20*R+21*Q ≤ 20*(n-1).choose 2 + 11*n + planeTotal z.k := by
        rcases hk with ⟨h0,hg⟩|he
        · rw [h0]
          apply hp'
          have := Nat.mul_le_mul_right n hg
          rw [mul_assoc] at this
          omega
        exact hp z.k (height_step hn0 hn hh (by omega) he)
      have he := final_credit hn0 hn l hs hh' hl' (by omega) hh hx hb ht
      exact step_band hn0 hn hMax hc hm hR (heavy_zero hW) (by simpa using he) (height_gap hn0 hn hu ha)
    exact ih (lt_of_not_ge hu) hz.2

end Girth
end
end Conjectures.Erdos272




