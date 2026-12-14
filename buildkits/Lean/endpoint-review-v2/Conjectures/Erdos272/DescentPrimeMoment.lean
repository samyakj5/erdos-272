module

public import Conjectures.Erdos272.DescentPrimeGrid
public import Conjectures.Erdos272.MillMoment

/-! The scaled moment bounds with the prime-refined grid error. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ}

namespace PairRay.RankPrime
theorem admit (hf : Good F) (hb : Inside n F)
    (ha : A ⊆ F) (hap : ∀ S ∈ A, AP S) (hg : G ⊆ F)
    (hk : ∀ S ∈ G, k ≤ S.card) (ht : t < k) (hx : x ∈ board n) :
    2 * mass G (rowWeight k t) x ≤ (exposed n A x).card + 2 * t * total n k := by
  have hu := (through_sub G x).trans hg
  have hv := star (k:=k) (hf.sub hu) (hb.sub hu) (star_through G x) hx
  have hw := use_exposed hf hb ha hap hu (star_through G x)
  have ha' := sum_le_sum (s:=through G x) (fun S hs => Rank.row
    (star_through G x hs) (hk S (through_sub G x hs)) ht)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at ha'
  exact ha'.trans (Nat.add_le_add hw (Nat.mul_le_mul_left _ hv))

theorem moment (hf : Good F) (hb : Inside n F)
    (ha : A ⊆ F) (hap : ∀ S ∈ A, AP S) (hg : G ⊆ F)
    (hk : ∀ S ∈ G, k ≤ S.card) (ht : t < k) :
    (2 * ∑ S ∈ G, rowWeight k t S)^2 ≤
      ∑ x ∈ board n, ((exposed n A x).card + 2 * t * total n k)^2 := by
  have hne (S : Block) (hS : S ∈ G) : S.Nonempty :=
    card_pos.mp (by have := hk S hS; omega)
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (square_mass (hf.sub hg) (hb.sub hg) hne _)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (admit hf hb ha hap hg hk ht hx) _


end PairRay.RankPrime

namespace ShortBound.RankPrime
open Holes
variable {a : ℤ} {Δ X u : ℕ}

theorem scaled_moment (l : Data n h A G a) (hv : PairRay.RankPrime.total n k*unit ≤ u*n^2)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : k ≤ h) (ht : t < k) :
    4*(k-1-t)^2 * (massSum G t * unit)^2 ≤ Mill.square Δ u t * n^5 := by
  have h₀ := PairRay.RankPrime.moment l.good l.inside subset_union_right (fun _ hi => (l.atlas.line hi).ap)
    subset_union_left (fun _ hs => hk.trans (l.big hs)) ht
  have h₁ := (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (weight G k t)) 2).trans h₀
  apply le_trans _ (Mill.shifted_moment l.atlas hu hv t)
  rw [show 4*(k-1-t)^2 * (massSum G t * unit)^2 =
    (2*((k-1-t)*massSum G t))^2 * unit^2 by ring]
  exact Nat.mul_le_mul_right _ h₁
theorem weighted_moment (l : Data n k A G a)
   (hv : PairRay.RankPrime.total n k*unit ≤ u*n^2) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (ht : t < k) (hf : n*Mill.square Δ u t ≤ 4*X*X) :
    (∑ S ∈ G, rowWeight k t S)*unit ≤ X*n^2 := by
  have h₀ := PairRay.RankPrime.moment l.good l.inside subset_union_right (fun _ hi => (l.atlas.line hi).ap)
    subset_union_left (fun _ hs => l.big hs) ht
  have h₁ := (Nat.mul_le_mul_right (unit^2) h₀).trans (Mill.shifted_moment l.atlas hu hv t)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  nlinarith only [h₁,Nat.mul_le_mul_right (n^4) hf]

end ShortBound.RankPrime
end
end Conjectures.Erdos272
