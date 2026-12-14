module

public import Conjectures.Erdos272.TidalMass
public import Conjectures.Erdos272.CrestMoment
public import Conjectures.Erdos272.Sleet

/-! Additional weight for each row reaching the larger threshold. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Tidal
open scoped Classical
open Holes ShortBound
variable {n m k t z u L δ N M Δ α β σ : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


def adaptive (k t : ℕ) (S : Block) := rowWeight (min S.card k) t S

theorem adaptive_le (k t : ℕ) (S : Block) : adaptive k t S ≤ rowWeight k t S :=
  Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (min_le_right ..) _)

theorem adaptive_row (hx : x ∈ S) (hk : k ≤ S.card) (ht : t < k) (δ : ℕ) :
    2 * adaptive (k+δ) t S ≤ (rowTriples S x).card + 2*t*(PairRay.Rank.bad S x (k+δ)).card := by
  have hs := PairRay.Rank.row hx (min_le_left S.card (k+δ)) (by omega : t < min S.card (k+δ))
  refine hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card ?_)) _)
  intro y hy
  obtain ⟨he,hf⟩ := mem_filter.mp hy
  obtain ⟨hd,hg⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hg.trans_le (min_le_right ..)⟩,hf⟩

theorem adaptive_admit (hf : Good F) (hb : Inside n F)
    (ha : A ⊆ F) (hap : ∀ S ∈ A, AP S) (hg : G ⊆ F)
    (hk : ∀ S ∈ G, k ≤ S.card) (ht : t < k) (hx : x ∈ board n) (δ : ℕ) :
    2 * mass G (adaptive (k+δ) t) x ≤ (exposed n A x).card +
      2 * t * PairRay.RankPrime.total n (k+δ) := by
  have hu := (through_sub G x).trans hg
  have hv := PairRay.RankPrime.star (k:=k+δ) (hf.sub hu) (hb.sub hu) (star_through G x) hx
  have hw := use_exposed hf hb ha hap hu (star_through G x)
  have ha' := sum_le_sum (s:=through G x) (fun S hs => adaptive_row
    (star_through G x hs) (hk S (through_sub G x hs)) ht δ)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at ha'
  exact ha'.trans (Nat.add_le_add hw (Nat.mul_le_mul_left _ hv))

theorem mass_le (G : Family) (x : ℤ) (k t : ℕ) :
    mass G (adaptive k t) x ≤ mass G (rowWeight k t) x :=
  sum_le_sum (fun S _ => adaptive_le _ _ S)


open ShortBound.Dawn
theorem point (l : Data n k A G a)
    (hv : PairRay.RankPrime.total n (k+δ)*unit ≤ u*n^2)
    (ht : t < k) (hx : x ∈ board n)
    (hh : x ≠ c → 2*mass G (adaptive (k+δ) t) x*unit ≤ L*n^2) :
    (2*mass G (adaptive (k+δ) t) x*unit)^2 +
      (if x ∈ (exterior n A).erase c then saving u t L*n^4 else 0) ≤
      ((exposed n A x).card*unit + 2*t*u*n^2)^2 := by
  have h₁ := adaptive_admit l.good l.inside subset_union_right (fun _ hi => (l.atlas.line hi).ap)
    subset_union_left (fun _ hs => l.big hs) ht hx δ
  have h₂ : 2*mass G (adaptive (k+δ) t) x*unit ≤ (exposed n A x).card*unit+2*t*u*n^2 := by
    nlinarith only [Nat.mul_le_mul_right unit h₁,Nat.mul_le_mul_left (2*t) hv]
  by_cases he : x ∈ (exterior n A).erase c ∧ L^2 ≤ (unit+2*t*u)^2
  · rw [ite_eq_left he.1,exposed_full (mem_erase.mp he.1).2]
    have hp := Nat.pow_le_pow_left (hh (mem_erase.mp he.1).1) 2
    have hu' : saving u t L + L^2 = (unit+2*t*u)^2 := Nat.sub_add_cancel he.2
    nlinarith only [hp,congrArg (fun b => b*n^4) hu']
  have he' : (if x ∈ (exterior n A).erase c then saving u t L*n^4 else 0) = 0 := by
    split
    next hm =>
      rw [saving,Nat.sub_eq_zero_of_le (le_of_not_ge (fun h => he ⟨hm,h⟩)),zero_mul]
    rfl
  rw [he',add_zero]
  exact Nat.pow_le_pow_left h₂ 2


end Tidal
end
end Conjectures.Erdos272
