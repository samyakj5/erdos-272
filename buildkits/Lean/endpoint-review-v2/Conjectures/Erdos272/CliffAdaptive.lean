module

public import Conjectures.Erdos272.CliffToll
public import Conjectures.Erdos272.TidalBonus

/-! Interface for a bound on omitted charges in an adaptive row moment. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Cliff
open scoped Classical
open Rank (early rank)
variable {n m N M k t p q i j v d e g r s a b : ℕ}
variable {F G : Family} {S T U V B C : Block} {x y z w : ℤ}

open Tidal Holes ShortBound
variable {A : Family} {δ K u : ℕ}

def Budget (n K t u : ℕ) : Prop :=
  ∀ ⦃F G A : Family⦄ ⦃x : ℤ⦄ ⦃k δ : ℕ⦄, Good F → Inside n F →
    A ⊆ F → (∀ S ∈ A, AP S) → G ⊆ F → (∀ S ∈ G, k ≤ S.card) →
    t < k → x ∈ board n → k+δ=K →
    2*mass G (adaptive K t) x*unit ≤ (exposed n A x).card*unit+2*t*u*n^2

theorem Budget.admit (hv : Budget n (k+δ) t u) (hf : Good F) (hb : Inside n F)
    (ha : A ⊆ F) (hap : ∀ S ∈ A, AP S) (hg : G ⊆ F)
    (hk : ∀ S ∈ G, k ≤ S.card) (ht : t < k) (hx : x ∈ board n) :
    2*mass G (adaptive (k+δ) t) x*unit ≤ (exposed n A x).card*unit+2*t*u*n^2 :=
  hv hf hb ha hap hg hk ht hx rfl

theorem adaptive_row (hx : x ∈ S) (hk : k ≤ S.card) (ht : t < k) (δ : ℕ) :
    2 * adaptive (k+δ) t S ≤ (rowTriples S x).card + 2*bill S x (k+δ) t := by
  have hs := row hx (min_le_left S.card (k+δ)) (by omega : t < min S.card (k+δ))
  refine hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_le_sum_of_subset ?_)) _)
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,he.trans_le (min_le_right ..)⟩

theorem budget (hn : N ≤ n) (hm : n ≤ M) (hle : K ≤ m)
    (ht : toll M m t M*unit ≤ t*u*N^2) : Budget n K t u := by
  intro F G A x k δ hf hb ha hap hg hk ht' hx he
  subst K
  have hu := (through_sub G x).trans hg
  have hv := star (hf.sub hu) (hb.sub hu) (star_through G x) hx hm hle t
  have hw := use_exposed hf hb ha hap hu (star_through G x)
  have ha' := sum_le_sum (s:=through G x) (fun S hs => adaptive_row
    (star_through G x hs) (hk S (through_sub G x hs)) ht' δ)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at ha'
  have h₁ := ha'.trans (Nat.add_le_add hw (Nat.mul_le_mul_left _ hv))
  unfold mass
  nlinarith only [Nat.mul_le_mul_right unit h₁,scaled hn ht]

end PairRay.Cliff

end
end Conjectures.Erdos272
