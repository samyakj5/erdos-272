module

public import Conjectures.Erdos272.Basic

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, Lemma
lem:pairs-graph and the ordinary-interval count in eq:pairs-window.
We combine the two endpoint lists with a rectangle excluded by a
central segment. The short triangle and the rectangle may overlap.
The argument below keeps the overlap term and proves the resulting
numerical comparison by completing squares. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADOrdinaryScore

/- The two regimes have height at least q*n/20. The minimum width
then gives an upper bound on L+M. Work over the integers so that the
completed-square identities use ordinary subtraction. -/
private def residual (n L M q : ℤ) :=
  (18*q*q-244)*n*n + (3840-720*q)*n*M + 2700*M*M + 7460*L*n -
    29400*L*M - 4825*L*L - (116384+360*q)*n - 71440*L - 14880*M - 1128976

set_option maxHeartbeats 1200000 in
private theorem residual_nonneg {n L M q : ℤ} (hn : 260 ≤ n) (hl : 0 ≤ L)
    (mode : (q = 8 ∧ 10*(L+M) ≤ 3*n) ∨ (q = 9 ∧ 100*(L+M) ≤ 37*n)) :
    0 ≤ residual n L M q := by
  have constant : 125130*n + 1128976 ≤ 500*n*n := by
    nlinarith only [hn,sq_nonneg (n-260)]
  have linear : 56560*L ≤ 220*n*L :=
    mul_le_mul_of_nonneg_right (by omega) hl
  have cross := mul_nonneg (show 0 ≤ n by omega) hl
  have square := sq_nonneg (n-15*L)
  rcases mode with ⟨rfl,h⟩|⟨rfl,h⟩
  · have move := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 19200*n+294000*L+148800-2700*(10*M+3*n-10*L) by omega)
    unfold residual
    linarith only [move,constant,linear,cross,square,sq_nonneg n,sq_nonneg L,hn]
  · have move := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 264000*n+2940000*L+1488000-2700*(100*M+37*n-100*L) by omega)
    unfold residual
    linarith only [move,constant,linear,cross,square,sq_nonneg n,sq_nonneg L,hn]

/- Lower the short-triangle side from t to u and its overlap side
from d to r. Both sides decrease, but the overlap decreases by at
most as much as the outer triangle. -/
private theorem trim {t d u r : ℤ} (hr : 0 ≤ r) (hd : r ≤ d)
    (ht : u ≤ t) (hu : r ≤ u) (small : d ≤ t) (diff : d+u ≤ t+r) :
    u*(u+1)-r*(r+1) ≤ t*(t+1)-d*(d+1) := by
  have h := mul_le_mul (show d-r ≤ t-u by omega)
    (show d+r+1 ≤ t+u+1 by omega) (by omega) (by omega)
  linarith only [h]

private theorem penalty {p b M a r : ℤ} (hr : 0 ≤ r)
    (near : r = 0 ∨ 3*r+2+4*a+M ≤ 2*(p+b)) :
    8*r*(r+1) ≤ (2*(p+b)-4*a-M)^2 := by
  rcases near with rfl|far
  · simpa using sq_nonneg (2*(p+b)-4*a-M)
  have h : 3*r+2 ≤ 2*(p+b)-4*a-M := by omega
  have square := mul_le_mul h h (by omega) (by omega)
  nlinarith only [square,sq_nonneg r,hr]

private theorem height_price {n M u q : ℤ} (hu : 0 ≤ u)
    (low : 20*(M+1) ≤ q*n) (high : q*n ≤ 20*(u+M+1)) :
    (q*n-20*M)*(q*n-20*M-20) ≤ 400*u*(u+1) := by
  have h := mul_le_mul (show q*n-20*M ≤ 20*(u+1) by omega)
    (show q*n-20*M-20 ≤ 20*u by omega) (by omega) (by omega)
  linarith only [h]

/- The first square pays for the overlap, after replacing e by
M(a−3). The second square comes from the imbalance p−b. Its tangent
at 2n uses the information 8L ≤ p+10. -/
set_option maxHeartbeats 1600000 in
private theorem compare {n L p b M a t d e u r q : ℤ}
    (hn : 260 ≤ n) (hl : 0 ≤ L) (len : L+p+b+M = n) (ext : 8*L ≤ p+10)
    (mode : (q = 8 ∧ 10*(L+M) ≤ 3*n) ∨ (q = 9 ∧ 100*(L+M) ≤ 37*n))
    (cost : M*a ≤ e+3*M)
    (trunc : u*(u+1)-r*(r+1) ≤ t*(t+1)-d*(d+1))
    (save : 8*r*(r+1) ≤ (2*(p+b)-4*a-M)^2)
    (price : (q*n-20*M)*(q*n-20*M-20) ≤ 400*u*(u+1)) :
    60*(p*b)+472*n+4319+95*(L*(n-1-L-p))+150*(p+b)+150*L+30*(d*(d+1)) ≤
      30*(p*p+b*b+2*L*(p+b)+L*L+t*(t+1)+2*(p-a)*(b-a)+e)+304*p := by
  have main := residual_nonneg hn hl mode
  have delta := mul_nonneg (show 0 ≤ n by omega) (sub_nonneg.mpr ext)
  have square := sq_nonneg (60*(p-b)+95*L+304-2*n)
  unfold residual at main
  subst n
  linarith only [main,delta,square,cost,trunc,save,price]

set_option maxHeartbeats 1200000 in
/-- Arithmetic form of the ordinary-row comparison. The hypotheses
allow the wider endpoint range 8L < p+11. -/
theorem score_wide {n L p b M h a : ℕ} (hn : 260 ≤ n)
    (len : L+p+b+M = n) (hb : 0 < b) (ext : 8*L < p+11)
    (wide : 63*n ≤ 100*(p+b)) (wider : 20*h ≤ 9*n → 7*n ≤ 10*(p+b))
    (high : 2*n ≤ 5*h) (ha₁ : a ≤ p) (ha₂ : a ≤ b) :
    let t := h-(M+1)
    let d := t-2*a
    let e := 2*((M+1)/2*(a-1-2))
    30*(p*p+b*b+2*L*(p+b)+L*L+t*(t+1)+2*(p-a)*(b-a)+e)+304*p ≥
      60*(p*b)+472*n+4319+95*(L*(n-1-L-p))+150*(p+b)+150*L+30*(d*(d+1)) := by
  let t := h-(M+1)
  let d := t-2*a
  let e := 2*((M+1)/2*(a-1-2))
  let u := min t (n/2-M)
  let r := u-2*a
  have branches : ∃ q : ℕ, ((q = 8 ∧ 10*(L+M) ≤ 3*n) ∨
      (q = 9 ∧ 100*(L+M) ≤ 37*n)) ∧ 20*(M+1) ≤ q*n ∧ q*n ≤ 20*(u+M+1) := by
    by_cases low : 20*h ≤ 9*n
    · have := wider low
      refine ⟨8,?_⟩
      unfold u t
      omega
    refine ⟨9,?_⟩
    unfold u t
    omega
  obtain ⟨q,mode,low,upper⟩ := branches
  have cost : M*a ≤ e+3*M := by
    have first := Nat.mul_le_mul_right (a-1-2) (show M ≤ 2*((M+1)/2) by omega)
    have last := Nat.mul_le_mul_left M (show a ≤ a-1-2+3 by omega)
    unfold e
    nlinarith only [first,last]
  have near : r = 0 ∨ 3*r+2+4*a+M ≤ 2*(p+b) := by
    unfold r u
    omega
  have trunc := trim (t := t) (d := d) (u := u) (r := r)
    (by omega) (by unfold d r u; omega) (by unfold u; omega)
    (by unfold r; omega) (by unfold d; omega) (by unfold d r u; omega)
  have save := penalty (p := p) (b := b) (M := M) (a := a) (r := r)
    (by omega) (by omega)
  have price := height_price (n := n) (M := M) (u := u) (q := q)
    (by omega) (by exact_mod_cast low) (by exact_mod_cast upper)
  have result := compare (n := n) (L := L) (p := p) (b := b) (M := M) (a := a) (q := q)
    (e := e) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast cost) trunc save price
  have tail : ((n-1-L-p : ℕ) : ℤ) = (n : ℤ)-1-L-p := by omega
  change 60*(p*b)+472*n+4319+95*(L*(n-1-L-p))+150*(p+b)+150*L+30*(d*(d+1)) ≤
    30*(p*p+b*b+2*L*(p+b)+L*L+t*(t+1)+2*(p-a)*(b-a)+e)+304*p
  apply Int.ofNat_le.mp
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_sub ha₁,Nat.cast_sub ha₂,tail] using result

theorem score {n L p b M h a : ℕ} (hn : 260 ≤ n) (_hu : n ≤ 299)
    (len : L+p+b+M = n) (_hp : 71 < p) (hb : 0 < b) (ext : 8*L < p+10)
    (wide : 63*n ≤ 100*(p+b)) (wider : 20*h ≤ 9*n → 7*n ≤ 10*(p+b))
    (high : 2*n ≤ 5*h) (_ha : 0 < a) (ha₁ : a ≤ p) (ha₂ : a ≤ b) :
    let t := h-(M+1)
    let d := t-2*a
    let e := 2*((M+1)/2*(a-1-2))
    30*(p*p+b*b+2*L*(p+b)+L*L+t*(t+1)+2*(p-a)*(b-a)+e)+304*p ≥
      60*(p*b)+472*n+4319+95*(L*(n-1-L-p))+150*(p+b)+150*L+30*(d*(d+1)) :=
  score_wide hn len hb (by omega) wide wider high ha₁ ha₂

end Conjectures.Erdos272.Middle.ADOrdinaryScore
