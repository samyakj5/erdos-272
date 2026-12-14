module

public import Conjectures.Erdos272.ReserveGridSieve

/-! Counting primitive pairs in a product and on a terminal segment. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n : ℕ}

theorem lost_product (S T : Block) (d : ℕ) :
    lost (S ×ˢ T) d = divisible S d ×ˢ divisible T d := by
  ext e
  simp only [lost,divisible,mem_filter,mem_product]
  tauto

theorem product_density (hS : Thin n S) (hT : Thin n T) :
    27/50*(S.card:ℚ)*T.card - ((S.card:ℚ)+T.card)*mass n - (sieve n).card ≤
      (sift (S ×ˢ T)).card := by
  have h1 : ∀ d ∈ sieve n, ((lost (S ×ˢ T) d).card:ℚ) ≤
      (S.card:ℚ)*T.card*wt d + ((S.card:ℚ)+T.card)*(1/d) + 1 := by
    intro d hd
    have hp : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (sieve_lb hd)
    rw [lost_product,card_product,Nat.cast_mul]
    apply (mul_le_mul (hS.bound d hp) (hT.bound d hp) (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans (hS.bound d hp))).trans
    unfold wt
    simp only [div_eq_mul_inv, ← inv_pow]
    exact le_of_eq (by ring)
  have h := sift_bound (fun e he => hS.range e.1 (mem_product.mp he).1)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h1
  rw [card_product,Nat.cast_mul] at h
  linarith only [h]

theorem lost_touch (S T : Block) (d : ℕ) :
    lost (touching S T) d = touching (divisible S d) (divisible T d) := by
  ext e
  simp only [lost,mem_filter,mem_touching,mem_pairs,divisible]
  tauto

theorem area_round {x y u v : ℚ} (hx : x ≤ u+1) (hy : y ≤ v+1)
    (hn : 0 ≤ y) (h : v ≤ u) :
    area x y - y/2 ≤ area u v + (u-v/2) + 1/8 := by
  have h1 := mul_le_mul_of_nonneg_right hx hn
  have h2 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)
  have h3 := sq_nonneg (y-v-1/2)
  unfold area
  linarith only [h1,h2,h3]

theorem touch_density (hS : Thin n S) (hT : Thin n T) (hs : T ⊆ S) :
    27/50*area S.card T.card - (T.card:ℚ)/2 -
      ((S.card:ℚ)-(T.card:ℚ)/2)*mass n - (sieve n).card/8 ≤
      (sift (touching S T)).card := by
  have ht : (T.card:ℚ) ≤ S.card := by exact_mod_cast card_le_card hs
  have h1 : ∀ d ∈ sieve n, ((lost (touching S T) d).card:ℚ) ≤
      area S.card T.card*wt d + ((S.card:ℚ)-(T.card:ℚ)/2)*(1/d) + 1/8 := by
    intro d hd
    have hp : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (sieve_lb hd)
    have sub : divisible T d ⊆ divisible S d := filter_subset_filter _ hs
    rw [lost_touch,touching_count sub]
    apply (area_round (hS.bound d hp) (hT.bound d hp) (Nat.cast_nonneg _)
      (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _))).trans
    unfold wt area
    simp only [div_eq_mul_inv, ← inv_pow]
    exact le_of_eq (by ring)
  have h := sift_bound (fun e he => hS.range e.1 (mem_pairs.mp (mem_touching.mp he).1).1)
    (area_nonneg (Nat.cast_nonneg _) ht) h1
  rw [touching_count hs] at h
  linarith only [h]

theorem all_density (hS : Thin n S) :
    27/100*(S.card:ℚ)^2 - (S.card:ℚ)/2 -
      (S.card:ℚ)/2*mass n - (sieve n).card/8 ≤ (sift (pairs S)).card := by
  have h := touch_density hS hS Subset.rfl
  rw [show touching S S = pairs S by ext e; simp only [mem_touching,mem_pairs]; tauto] at h
  unfold area at h
  linarith only [h]

end ReserveGrid

end
end Conjectures.Erdos272
