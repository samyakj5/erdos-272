module

public import Conjectures.Erdos272.LayerCost
public import Conjectures.Erdos272.RayErrors

/-! Three independent bounds for the total clipped fringe mass. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound

open Holes
variable {a : ℤ} {r Δ H v : ℕ}

/-- These constants are proved on every board starting at 5,000. -/
def pointRate : ℕ := 6500
def pairRate : ℕ := 69000
def reserve (n : ℕ) := 65*n^2/10000
def error (t : ℕ) := 2*t*pointRate
def factor (t : ℕ) := unit + t*pairRate
def squareFactor (Δ t : ℕ) :=
  min unit (6*Δ) * (unit + 2*error t) + error t * error t

theorem reserve_le (n : ℕ) : reserve n * unit ≤ pointRate*n^2 := by
  have := Nat.div_mul_le_self (65*n^2) 10000
  unfold reserve pointRate unit
  nlinarith only [this]

theorem pair_le (n : ℕ) : 69*n/1000 * unit ≤ pairRate*n := by
  have := Nat.div_mul_le_self (69*n) 1000
  unfold pairRate unit
  nlinarith only [this]

theorem total (ha : Atlas n A a) (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    (∑ x ∈ board n, (exposed n A x).card)*unit ≤ min unit (6*Δ) * n^3 := by
  rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · have hj := sum_le_sum (s:=board n) (fun x _ => exposed_le n A x)
    rw [sum_const,smul_eq_mul,card_board] at hj
    nlinarith only [Nat.mul_le_mul_right unit hj]
  nlinarith only [Nat.mul_le_mul_right unit ha.total,Nat.mul_le_mul_left (3*n) hu]

private theorem moments {b c v : ℕ} (hb : b*unit ≤ c*n^2)
    (hv : (∑ x ∈ board n, (exposed n A x).card)*unit ≤ v*n^3) :
    (∑ x ∈ board n, ((exposed n A x).card+b)^2) * unit^2 ≤
      (v*(unit+2*c)+c*c)*n^5 := by
  have hh (x : ℤ) (_ : x ∈ board n) :
      ((exposed n A x).card+b)^2 ≤ (exposed n A x).card*(n^2+2*b)+b^2 := by
    nlinarith only [Nat.mul_le_mul_left (exposed n A x).card (exposed_le n A x)]
  have he := sum_le_sum hh
  rw [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,card_board] at he
  have hp : (n^2+2*b)*unit ≤ (unit+2*c)*n^2 := by nlinarith only [hb]
  have hr := Nat.mul_le_mul hv hp
  have hs := Nat.mul_le_mul_left n (Nat.pow_le_pow_left hb 2)
  nlinarith only [hr,hs,Nat.mul_le_mul_right (unit^2) he]

structure Limits (n h : ℕ) (A G : Family) (a : ℤ) : Prop extends Data n h A G a where
  cover : ∀ t : ℕ, massSum G t ≤ h^2 * (n+t*(69*n/1000))
  hit : ∃ B : Block, B ⊆ board n ∧ B.card ≤ h ∧ ∀ S ∈ G, ∃ x ∈ B, x ∈ S

theorem Limits.pair (l : Limits n h A G a) (hh : h ≤ H) (t : ℕ) :
    massSum G t * unit ≤ H^2 * factor t * n := by
  have h₀ : (n+t*(69*n/1000))*unit ≤ factor t*n := by
    unfold factor
    nlinarith only [Nat.mul_le_mul_left t (pair_le n)]
  rw [mul_assoc (H^2)]
  apply (Nat.mul_le_mul_right unit (l.cover t)).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hh _) h₀

theorem Limits.moment (l : Limits n h A G a) (hn : 5000 ≤ n)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (ht : t < k) :
    4*(k-1-t)^2 * (massSum G t * unit)^2 ≤ squareFactor Δ t * n^5 := by
  have he := (PairRay.budget5000 hn).moment l.good l.inside subset_union_right
    (fun _ hi => (l.atlas.line hi).ap) subset_union_left
    (fun _ hs => hk.trans (l.big hs)) ht
  have hm : 2*t*reserve n * unit ≤ error t*n^2 := by
    unfold error
    nlinarith only [Nat.mul_le_mul_left (2*t) (reserve_le n)]
  have hs := moments hm (total l.atlas hu)
  have ht' := (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (weight G k t)) 2).trans he
  apply le_trans _ hs
  rw [show 4*(k-1-t)^2 * (massSum G t * unit)^2 =
    (2*((k-1-t)*massSum G t))^2 * unit^2 by ring]
  exact Nat.mul_le_mul_right _ ht'

theorem Limits.hitting (l : Limits n h A G a) (hn : 5000 ≤ n) (ht : t < h) :
    2*(h-1-t)*(massSum G t*unit) ≤ h*(unit+error t)*n^2 := by
  obtain ⟨B,hB,hc,hi⟩ := l.hit
  have he := (PairRay.budget5000 hn).hitting (l.good.sub subset_union_left)
    (l.inside.sub subset_union_left) (fun _ hs => l.big hs) ht hB hi
  have hm := ((Nat.mul_le_mul_left 2 (weight G h t)).trans he).trans
    (Nat.mul_le_mul_right _ hc)
  change 2*_ ≤ h*(n^2+2*t*reserve n) at hm
  unfold error
  nlinarith only [Nat.mul_le_mul_right unit hm,Nat.mul_le_mul_left (h*(2*t)) (reserve_le n)]

end ShortBound

end
end Conjectures.Erdos272
