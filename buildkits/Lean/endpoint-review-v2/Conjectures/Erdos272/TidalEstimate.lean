module

public import Conjectures.Erdos272.TidalSquare

/-! Put the conditional and unconditional moment estimates on the same scale. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Tidal
open scoped Classical
open Holes ShortBound
variable {δ n m k t z u L : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


open ShortBound.Dawn (saving)
variable {N M p Δ β α X J : ℕ} {d : ℤ}

def forecast (N Δ u t L α β X J : ℕ) :=
  7*ShortBound.Crest.square N Δ u t L α β X + edges N β L (2*t*u) + half_cost J (2*t*u)

set_option maxHeartbeats 1800000

theorem View.account (v : View n H K b c) (l : Data n k A G a) (hb : Pine.Band n A α β)
    (hg : Good (G ∪ (A ∪ H))) (hi : Inside n (G ∪ (A ∪ H))) (hp : ∀ T ∈ H, AP T)
    (hn : 300 ≤ n) (hN : 0 < N) (hle : N ≤ n)
    (hv : PairRay.RankPrime.total n (k+δ)*unit ≤ u*n^2) (ht : t < k)
    (hc : ∀ x ∈ board n, x ≠ d → 2*mass G (adaptive (k+δ) t) x*unit ≤ L*n^2)
    (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hj : deficit (half n) K * unit ≤ 4*J*(half n)^2) (X : ℕ) :
    8*(∑ x ∈ board n, debit G (k+δ) t x) ≤ forecast N Δ u t L α β X J*n^5 := by
  have h₁ := v.interior l hg hi hp hn hv ht
  have h₂ := outside l hv ht hc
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

theorem View.weighted (v : View n H K b c) (l : Data n k A G a) (hb : Pine.Band n A α β)
    (hg : Good (G ∪ (A ∪ H))) (hi : Inside n (G ∪ (A ∪ H))) (hp : ∀ T ∈ H, AP T)
    (hn : 300 ≤ n) (hN : 0 < N) (hle : N ≤ n) (hM : n ≤ M)
    (hv : PairRay.RankPrime.total n (k+δ)*unit ≤ u*n^2) (ht : t < k)
    (hc : ∀ x ∈ board n, x ≠ d → 2*mass G (adaptive (k+δ) t) x*unit ≤ L*n^2)
    (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hj : deficit (half n) K * unit ≤ 4*J*(half n)^2)
    (hf : M*forecast N Δ u t L α β X J*(k*M-(k-1)^2) ≤ 32*p*p*(k*M)) :
    (∑ S ∈ G, adaptive (k+δ) t S)*unit ≤ p*n^2 := by
  have hw := v.account l hb hg hi hp hn hN hle hv ht hc hu hj X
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


end
end Conjectures.Erdos272
