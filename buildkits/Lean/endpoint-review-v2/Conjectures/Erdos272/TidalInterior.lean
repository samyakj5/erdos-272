module

public import Conjectures.Erdos272.TidalPanel

/-! A smaller incidence moment when the progression family of step two is large. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Tidal
open scoped Classical
open Holes ShortBound
variable {δ n m k t z u L : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


def pay (n : ℕ) (A : Family) (z : ℕ) (x : ℤ) :=
  ((exposed n A x).card*unit+z*n^2)^2

def debit (G : Family) (k t : ℕ) (x : ℤ) :=
  (2*mass G (adaptive k t) x*unit)^2

theorem pay_le (n : ℕ) (A : Family) (z : ℕ) (x : ℤ) :
    pay n A z x ≤ (unit+z)^2*n^4 := by
  have he : (exposed n A x).card*unit+z*n^2 ≤ (unit+z)*n^2 := by
    rw [add_mul,mul_comm unit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (exposed_le ..)) _
  exact (Nat.pow_le_pow_left he 2).trans_eq (by ring)

theorem debit_le (l : Data n k A G a)
    (hv : PairRay.RankPrime.total n (k+δ)*unit ≤ u*n^2)
    (ht : t < k) (hx : x ∈ board n) :
    debit G (k+δ) t x ≤ pay n A (2*t*u) x := by
  have h₁ := adaptive_admit l.good l.inside subset_union_right (fun _ hi => (l.atlas.line hi).ap)
    subset_union_left (fun _ hs => l.big hs) ht hx δ
  apply Nat.pow_le_pow_left
  nlinarith only [Nat.mul_le_mul_right unit h₁,Nat.mul_le_mul_left (2*t) hv]

theorem discount {s p f : ℕ} (h : 4*s ≤ 3*p+4*f) :
    4*s^2 ≤ 3*p^2+16*f^2 := by
  have hq := Nat.pow_le_pow_left h 2
  zify at hq ⊢
  nlinarith only [hq,sq_nonneg ((p:ℤ)-4*f)]

theorem supplement (hn : 300 ≤ n) (z : ℕ) : z*n^2+4*n*unit ≤ 4*((z+13334)*(half n)^2) := by
  have hw : n ≤ 2*half n := by unfold half; omega
  unfold unit
  nlinarith only [Nat.mul_le_mul_right n hn,Nat.pow_le_pow_left hw 2,
    Nat.mul_le_mul_left z (Nat.pow_le_pow_left hw 2)]

theorem View.joint (v : View n H K b c) (l : Data n k A G a)
    (hg : Good (G ∪ (A ∪ H))) (hi : Inside n (G ∪ (A ∪ H)))
    (hp : ∀ T ∈ H, AP T) (hn : 300 ≤ n)
    (hv : PairRay.RankPrime.total n (k+δ)*unit ≤ u*n^2)
    (ht : t < k) (hx : x ∈ panel n b) :
    4*debit G (k+δ) t x ≤ 3*pay n A (2*t*u) x+16*pay (half n) K (2*t*u+13334) (project b x) := by
  have h₁ := adaptive_admit hg hi subset_union_right
    (fun T hi => (mem_union.mp hi).elim (fun h => (l.atlas.line h).ap) (hp T))
    subset_union_left (fun _ hs => l.big hs) ht (mem_filter.mp hx).1 δ
  apply discount
  nlinarith only [Nat.mul_le_mul_right unit h₁,Nat.mul_le_mul_left (2*t) hv,
    Nat.mul_le_mul_right unit (v.fill l.atlas (mem_filter.mp hx).2),supplement hn (2*t*u)]

theorem combine (A U : Block) (hs : U ⊆ A) (f g q : ℤ → ℕ) (L : ℕ)
    (h₁ : ∀ x ∈ A, f x ≤ g x) (h₂ : ∀ x ∈ U, 4*f x ≤ 3*g x+16*q x)
    (h₃ : (∑ x ∈ A, g x) ≤ 2*(∑ x ∈ U, g x)+2*L) :
    8*(∑ x ∈ A, f x) ≤ 7*(∑ x ∈ A, g x)+2*L+32*(∑ x ∈ U, q x) := by
  have he := sum_le_sum (s:=A \ U) (fun x hx => h₁ x (mem_sdiff.mp hx).1)
  have hh := sum_le_sum h₂
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  rw [← sum_sdiff hs (f:=f),← sum_sdiff hs (f:=g)]
  rw [← sum_sdiff hs (f:=g)] at h₃
  omega

theorem View.interior (v : View n H K b c) (l : Data n k A G a)
    (hg : Good (G ∪ (A ∪ H))) (hi : Inside n (G ∪ (A ∪ H)))
    (hp : ∀ T ∈ H, AP T) (hn : 300 ≤ n)
    (hv : PairRay.RankPrime.total n (k+δ)*unit ≤ u*n^2)
    (ht : t < k) :
    8*(∑ x ∈ region A, debit G (k+δ) t x) ≤
      7*(∑ x ∈ region A, pay n A (2*t*u) x)+2*((unit+2*t*u)^2*n^4)+
      32*(∑ x ∈ board (half n), pay (half n) K (2*t*u+13334) x) := by
  have he := panel_sum l.atlas b (pay n A (2*t*u)) (fun x _ => pay_le n A _ x)
    (fun x => Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right unit
      (card_le_card (round_exposed l.atlas))) _) 2)
  refine (combine (region A) (region A ∩ panel n b) inter_subset_left
    (debit G (k+δ) t) (pay n A (2*t*u)) (fun x => pay (half n) K (2*t*u+13334) (project b x)) _
    (fun _ hx => debit_le l hv ht (l.atlas.sub hx))
    (fun _ hx => v.joint l hg hi hp hn hv ht (mem_inter.mp hx).2) he).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 32 (v.sum_projection inter_subset_right _)) _

end Tidal


end
end Conjectures.Erdos272
