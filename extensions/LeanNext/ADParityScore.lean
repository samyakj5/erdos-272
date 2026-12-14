module

public import Conjectures.Erdos272.Basic

/-!
Arithmetic for the additional parity deduction in the first graph
branch of Proposition prop:pairs-long, paper/tex/pairs.tex (eq:pairs-two).
The length relation makes the endpoint imbalance d=p-b useful. Retain
a multiple of its lower bound, then complete the square in d. The
remaining main quadratic is affine in L, so it suffices to control
its two ends. All rounding is accounted for before this calculation.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADParityScore

private theorem main_term {n L M : ℤ} (hn : 0 ≤ n) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (room : 100*(L+M) ≤ 37*n) :
    0 ≤ 10*n*n - 81*n*M + 225*M*M + 280*n*L - 1080*M*L := by
  by_cases h : 1080*M ≤ 280*n
  · have endpt := mul_nonneg (sub_nonneg.mpr h) hl
    linear_combination endpt + sq_nonneg (15*M-3*n) + sq_nonneg n + 9*mul_nonneg hn hm
  have endpt := mul_nonneg (show 0 ≤ 1080*M-280*n by omega)
    (show 0 ≤ 37*n-100*M-100*L by omega)
  suffices 0 ≤ 100*(10*n*n - 81*n*M + 225*M*M + 280*n*L - 1080*M*L) by omega
  linear_combination endpt + sq_nonneg (360*M-106*n) + 124*sq_nonneg n +
    260*mul_nonneg hn hm + 900*sq_nonneg M

private theorem remainder {n L M : ℤ} (hn : 260 ≤ n) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (top : L ≤ n) :
    0 ≤ 4972*n*n + 240*n*M + 5500*n*L - 3125*L*L + 1200*M*L -
      1246720*n - 4800*M - 425600*L - 10755680 := by
  have board : 0 ≤ 4972*n*n - 1246720*n - 10755680 := by
    have residual : 0 ≤ 46000*n - 10755680 := by omega
    linear_combination 4972*mul_nonneg (show 0 ≤ n-260 by omega) (show 0 ≤ n by omega) +
      residual
  have left := mul_nonneg (show 0 ≤ 5500*n-3125*L-425600 by omega) hl
  have right := mul_nonneg (show 0 ≤ 240*n-4800 by omega) hm
  linear_combination board + left + right + 1200*mul_nonneg hm hl

/-- Fifty times the slack after bounding the two deductions and V. -/
private def gap (n L M d : ℤ) : ℤ :=
  204*n*n - 450*n*M + 1125*M*M + (625*n+875*L-5375*M+2375*d-2850)*L +
    1500*d*d + 7600*d - 24700*n - 100*M - 214450

private theorem gap_nonneg {n L M d : ℤ} (hn : 260 ≤ n) (hl : 0 ≤ L)
    (hm : 0 ≤ M) (room : 100*(L+M) ≤ 37*n) (ext : 17*L+M ≤ d+n+28) :
    0 ≤ gap n L M d := by
  have h₀ : 0 ≤ n := by omega
  have main := main_term h₀ hl hm room
  have rem := remainder hn hl hm (by omega)
  have edge := mul_nonneg h₀ (show 0 ≤ d-17*L-M+n+28 by omega)
  suffices 0 ≤ 48*gap n L M d by omega
  unfold gap
  linear_combination 2400*edge + 5*sq_nonneg (120*d+95*L+304-2*n) + rem + 240*main

private theorem estimate {n L p b M t e V : ℤ} (hn : 260 ≤ n) (hl : 0 ≤ L)
    (hm : 0 ≤ M) (len : L+p+b+M = n) (ext : 8*L ≤ p+14)
    (wide : 63*n ≤ 100*(p+b)) (small : 1000*V ≤ 6*(n*n))
    (ht : (2*n-5*M-5)^2 ≤ 25*(t*t)) (he : M*(2*n-8-M) ≤ 4*e) :
    60*(p*b)+472*n+4319+120*V+95*(L*(n-1-L-p))+150*(p+b)+150*L ≤
      30*(p*p+b*b+2*L*(p+b)+L*L+t*t+e)+304*p := by
  have h := gap_nonneg (d := p-b) hn hl hm (by omega) (by omega)
  unfold gap at h
  have eq : b = n-L-p-M := by omega
  suffices 50*(60*(p*b)+472*n+4319+120*V+95*(L*(n-1-L-p))+150*(p+b)+150*L) ≤
      50*(30*(p*p+b*b+2*L*(p+b)+L*L+t*t+e)+304*p) by omega
  rw [eq] at h ⊢
  linear_combination h + 60*ht + 375*he + 6*small

/-- Version retaining the wider endpoint range. No upper bound on n
or separate lower bound on p is needed. -/
theorem score_wide {n L p b M h V : ℕ} (hn : 260 ≤ n) (len : L+p+b+M = n)
    (hb : 0 < b) (ext : 8*L < p+15) (wide : 63*n ≤ 100*(p+b))
    (high : 2*n ≤ 5*h) (small : 1000*V ≤ 6*(n*n)) :
    let t := h-(M+1)
    let e := ((M+1)/2)*(2*(n/2-1)-(M+1)/2-1)
    30*(p*p+b*b+2*L*(p+b)+L*L+t*t+e)+304*p ≥
      60*(p*b)+472*n+4319+120*V+95*(L*(n-1-L-p))+150*(p+b)+150*L := by
  let t := h-(M+1)
  let r := (M+1)/2
  let u := 2*(n/2-1)-r-1
  let e := r*u
  have ht : (2*(n:ℤ)-5*(M:ℤ)-5)^2 ≤ 25*((t:ℤ)*(t:ℤ)) := by
    have minus : 0 ≤ 5*(t:ℤ)-(2*(n:ℤ)-5*(M:ℤ)-5) := by omega
    have plus : 0 ≤ 5*(t:ℤ)+(2*(n:ℤ)-5*(M:ℤ)-5) := by omega
    linear_combination mul_nonneg minus plus
  have he : (M:ℤ)*(2*(n:ℤ)-8-(M:ℤ)) ≤ 4*(e:ℤ) := by
    have tail := mul_nonneg (Int.natCast_nonneg r) (show 0 ≤ (u:ℤ)+4+(r:ℤ)-(n:ℤ) by omega)
    have mid := mul_nonneg (show 0 ≤ 2*(r:ℤ)-(M:ℤ) by omega)
      (show 0 ≤ 2*(n:ℤ)-8-2*(r:ℤ)-(M:ℤ) by omega)
    unfold e
    rw [Nat.cast_mul]
    linear_combination 4*tail + mid
  have sv := Int.ofNat_le.mpr small
  simp only [Nat.cast_mul,Nat.cast_ofNat] at sv
  have sub : (↑(n-1-L-p : ℕ) : ℤ) = (n:ℤ)-1-L-p := by omega
  change 60*(p*b)+472*n+4319+120*V+95*(L*(n-1-L-p))+150*(p+b)+150*L ≤
    30*(p*p+b*b+2*L*(p+b)+L*L+t*t+e)+304*p
  apply Int.ofNat_le.mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,sub]
  exact estimate (by omega) (Int.natCast_nonneg L) (Int.natCast_nonneg M)
    (by omega) (by omega) (by omega) sv ht he

theorem score {n L p b M h V : ℕ} (hn : 260 ≤ n) (_hu : n ≤ 299)
    (len : L+p+b+M = n) (_hp : 71 < p) (hb : 0 < b) (ext : 8*L < p+10)
    (wide : 63*n ≤ 100*(p+b)) (high : 2*n ≤ 5*h) (small : 1000*V ≤ 6*(n*n)) :
    let t := h-(M+1)
    let e := ((M+1)/2)*(2*(n/2-1)-(M+1)/2-1)
    30*(p*p+b*b+2*L*(p+b)+L*L+t*t+e)+304*p ≥
      60*(p*b)+472*n+4319+120*V+95*(L*(n-1-L-p))+150*(p+b)+150*L :=
  score_wide hn len hb (by omega) wide high small

end Conjectures.Erdos272.Middle.ADParityScore
