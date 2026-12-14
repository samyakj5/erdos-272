module

public import Conjectures.Erdos272.MillDominantHoles
public import Conjectures.Erdos272.DescentRows

/-! Free tangent parameter in the exposed triple bound. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical

namespace Holes
variable {n k : ℕ} {A : Family} {a : ℤ}

theorem degree_tangent {r m q D T k : ℕ} (hk : k ≤ 1500)
    (hn : 0 < n) (hr : r ≤ n) (hD : n^2-r^2+2*m ≤ D) (hq : m^2 ≤ n*q)
    (hs : T+r^3+q ≤ n^3+3*r*m) :
    1000000*T + 1000*k*n*D ≤ 1500000*n*D + k^2*n^3 := by
  apply Nat.le_of_mul_le_mul_left _ hn
  zify [Nat.pow_le_pow_left hr 2] at hr hD hq hs ⊢
  have hp : 0 ≤ ((n:ℤ)-r)^2*(n^2 + 2*(n:ℤ)*r - r^2) := by
    apply mul_nonneg (sq_nonneg _)
    have hn' : (r:ℤ)^2 ≤ (n:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left (by omega : r ≤ n) 2
    linarith [show 0 ≤ (n:ℤ)*r by positivity]
  have ht := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ 2*(n:ℤ)-r by omega)) (Int.natCast_nonneg m)
  have hu := sq_nonneg (500*((n:ℤ)^2-r^2+2*m) - (k:ℤ)*n^2)
  have hv : 0 ≤ 1500-(k:ℤ) := by omega
  have hw := mul_le_mul_of_nonneg_left hD (mul_nonneg hv (sq_nonneg (n:ℤ)))
  linarith only [hp,ht,hu,hq,mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg n),hw]

theorem Atlas.tangent_total (h : Atlas n A a) (hn : 0 < n) (hk : k ≤ 1500) :
    1000000*(∑ x ∈ board n, (exposed n A x).card) + 1000*k*n*deficit n A ≤
      1500000*n*deficit n A + k^2*n^3 :=
  degree_tangent hk hn h.size h.deficit_graph h.graph_square h.exposed_degrees

end Holes

namespace WorstPoint
open Holes ShortBound
variable {n k b h : ℕ} {A G : Family} {a : ℤ}

theorem tangent1000 (l : Data n h A G a) (hn : 1000 ≤ n) (hh : 2 ≤ h) (hk : k ≤ 1500)
    (hb : b*n ≤ 1000*h*(h-2)) :
    2000*b*G.card + 1000*k*deficit n A ≤ 1500000*deficit n A + (k^2+47000)*n^2 := by
  have hc := counted1000 l hn hh
  have he := l.atlas.tangent_total (by omega) hk
  have hu := Nat.mul_div_le (235*n^2) 10000
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  linarith only [hc,he,Nat.mul_le_mul_right G.card hb,Nat.mul_le_mul_left n hu]

end WorstPoint
end
end Conjectures.Erdos272
