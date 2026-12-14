module

public import Conjectures.Erdos272.CliffInside

/-! Insert the reduced local charges in both incidence moments. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Tidal

open Holes ShortBound
open scoped Classical
variable {δ n m k t z u L N M p Δ β α X D J : ℕ} {A G F H K : Family} {a b c d x y w : ℤ} {S T : Block}

open ShortBound.Dawn (saving)
set_option maxHeartbeats 1800000
theorem View.cliff_account (v : View n H K b c) (l : Data n k A G a) (hb : Pine.Band n A α β)
    (hg : Good (G ∪ (A ∪ H))) (hi : Inside n (G ∪ (A ∪ H))) (hp : ∀ T ∈ H, AP T)
    (hn : 300 ≤ n) (hN : 0 < N) (hle : N ≤ n)
    (hv : PairRay.Cliff.Budget n (k+δ) t u) (ht : t < k)
    (hc : ∀ x ∈ board n, x ≠ d → 2*mass G (adaptive (k+δ) t) x*unit ≤ L*n^2)
    (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hj : deficit (half n) K * unit ≤ 4*J*(half n)^2) (X : ℕ) :
    8*(∑ x ∈ board n, debit G (k+δ) t x) ≤ forecast N Δ u t L α β X J*n^5 := by
  have h₁ := v.cliff_interior l hg hi hp hn hv ht
  have h₂ := cliff_outside l hv ht hc
  have h₃ := edge_cost hb hN hle h₂
  have h₄ := v.half_square hn hj (2*t*u)
  have h₅ : (∑ x ∈ board n, pay n A (2*t*u) x) ≤
      ShortBound.Crest.square N Δ u t L α β X*n^5 + ((exterior n A).erase d).card*(saving u t L*n^4) :=
    ShortBound.Crest.shifted l.atlas hb hN hle hu L u t X d
  have he (f : ℤ → ℕ) : (∑ x ∈ exterior n A, f x) + (∑ x ∈ region A, f x) =
      ∑ x ∈ board n, f x := sum_sdiff l.atlas.sub
  rw [← he] at h₅ ⊢
  unfold forecast
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

theorem View.cliff_weighted (v : View n H K b c) (l : Data n k A G a) (hb : Pine.Band n A α β)
    (hg : Good (G ∪ (A ∪ H))) (hi : Inside n (G ∪ (A ∪ H))) (hp : ∀ T ∈ H, AP T)
    (hn : 300 ≤ n) (hN : 0 < N) (hle : N ≤ n) (hM : n ≤ M)
    (hv : PairRay.Cliff.Budget n (k+δ) t u) (ht : t < k)
    (hc : ∀ x ∈ board n, x ≠ d → 2*mass G (adaptive (k+δ) t) x*unit ≤ L*n^2)
    (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hj : deficit (half n) K * unit ≤ 4*J*(half n)^2)
    (hf : M*forecast N Δ u t L α β X J*(k*M-(k-1)^2) ≤ 32*p*p*(k*M)) :
    (∑ S ∈ G, adaptive (k+δ) t S)*unit ≤ p*n^2 := by
  have hw := v.cliff_account l hb hg hi hp hn hN hle hv ht hc hu hj X
  have hm := bounded (l.good.sub subset_union_left) (l.inside.sub subset_union_left)
    (fun _ hs => l.big hs) (by omega : 0 < k) (Nat.mul_le_mul_left k (show n-1 ≤ M by omega)) (adaptive (k+δ) t)
  have he : (∑ x ∈ board n, debit G (k+δ) t x) =
      4*unit^2*(∑ x ∈ board n, (mass G (adaptive (k+δ) t) x)^2) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by unfold debit; ring)
  rw [he] at hw
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 32*(k*M) by
    have hk : 0 < k := by omega
    have hM' : 0 < M := by omega
    positivity)
  have hh₁ := (Nat.mul_le_mul_right (k*M-(k-1)^2)
    (Nat.mul_le_mul_right (forecast N Δ u t L α β X J) hM)).trans hf
  nlinarith only [Nat.mul_le_mul_right (k*M-(k-1)^2) hw,Nat.mul_le_mul_left (32*unit^2) hm,
    Nat.mul_le_mul_right (n^4) hh₁]

end Tidal

namespace ShortBound.Crest
open Tidal

open Holes ShortBound
open scoped Classical
variable {δ n m k t z u L N M p Δ β α X D J : ℕ} {A G F H K : Family} {a b c d x y w : ℤ} {S T : Block}

theorem cliff_excess (l : Data n k A G a) (hb : Pine.Band n A α β)
    (hN : 0 < N) (hn : N ≤ n) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : PairRay.Cliff.Budget n (k+δ) t u) (ht : t < k)
    (hc : ∀ x ∈ board n, x ≠ c → 2*mass G (adaptive (k+δ) t) x*unit ≤ L*n^2)
    (hD : n ≤ D) (hf : D*square N Δ u t L α β X*(k*D-(k-1)^2) ≤ 4*M*M*(k*D)) :
    (∑ S ∈ G, adaptive (k+δ) t S)*unit ≤ M*n^2 := by
  have hm := Tidal.bounded (l.good.sub subset_union_left) (l.inside.sub subset_union_left)
    (fun _ hs => l.big hs) (by omega : 0 < k) (Nat.mul_le_mul_left k (show n-1 ≤ D by omega)) (adaptive (k+δ) t)
  have hh := sum_le_sum (s:=board n) (fun x hx => Tidal.cliff_point l hv ht hx (hc x hx))
  have hh' : (board n).filter (· ∈ (exterior n A).erase c) = (exterior n A).erase c := by
    rw [filter_mem_eq_inter]
    exact inter_eq_right.mpr ((erase_subset ..).trans sdiff_subset)
  rw [sum_add_distrib,← sum_filter,hh',sum_const,smul_eq_mul] at hh
  have hw := Nat.le_of_add_le_add_right
    (hh.trans (shifted l.atlas hb hN hn hu L u t X c))
  have he : (∑ x ∈ board n, (2*mass G (adaptive (k+δ) t) x*unit)^2) =
      4*unit^2*(∑ x ∈ board n, (mass G (adaptive (k+δ) t) x)^2) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he] at hw
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*(k*D) by
    have hk : 0 < k := by omega
    have hD' : 0 < D := by omega
    positivity)
  have hh₁ := (Nat.mul_le_mul_right (k*D-(k-1)^2)
    (Nat.mul_le_mul_right (square N Δ u t L α β X) hD)).trans hf
  nlinarith only [Nat.mul_le_mul_right (k*D-(k-1)^2) hw,Nat.mul_le_mul_left (4*unit^2) hm,
    Nat.mul_le_mul_right (n^4) hh₁]

end ShortBound.Crest

end
end Conjectures.Erdos272
