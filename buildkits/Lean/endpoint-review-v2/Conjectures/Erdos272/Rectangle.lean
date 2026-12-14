module

public import Conjectures.Erdos272.Primitive

/-! The sharp loss of at most one pair on a filled rectangle. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


private theorem table_check : ∀ w ∈ range 49, 4 ≤ w →
    w*w/4+w+(∑ a ∈ sieve w, (w/a).choose 2) ≤ w.choose 2 +
      (if w = 6 ∨ w = 10 ∨ w = 12 then 4 else 3) := by
  set_option maxHeartbeats 1000000 in
    set_option maxRecDepth 4000 in decide +kernel

theorem product_bound (l r : ℕ) : l*r ≤ (l+r)*(l+r)/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rcases le_total l r with h|h <;> nlinarith

theorem rectangle_bound {l r : ℕ} (hl : 2 ≤ l) (hr : 2 ≤ r) :
    l*r+(l+r) ≤ (prim l r).card+3 := by
  have b := product_bound l r
  by_cases h : 49 ≤ l+r
  · have hs : 2 * (l+r)^2 + 200 ≥ 100 * (l+r) := by
      nlinarith [Nat.mul_le_mul (show 49 ≤ l+r from h) (show 49 ≤ l+r from h)]
    have hc := prim_density l r
    rw [sq] at hs hc
    omega
  have h1 := bad_cover l r
  have h2 : (∑ a ∈ sieve (l+r), (pairs (mults l r a)).card)
      ≤ ∑ a ∈ sieve (l+r), ((l+r)/a).choose 2 := by
    apply sum_le_sum
    intro a ha
    rw [card_pairs]
    exact Nat.choose_le_choose 2 (mults_le' (by have := sieve_lb ha; omega))
  have h3 := table_check (l+r) (mem_range.mpr (by omega)) (by omega)
  split at h3
  · rename_i hx
    by_cases he : l = r
    · subst r
      rcases (show l = 3 ∨ l = 5 ∨ l = 6 by omega) with rfl|rfl|rfl
      all_goals
        set_option maxRecDepth 4000 in decide +kernel
    have hlt : l*r < (l+r)*(l+r)/4 := by
      have hs : l+2 ≤ r ∨ r+2 ≤ l := by omega
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      rcases hs with e|e
      · nlinarith
      · nlinarith
    omega
  · omega

end
end Conjectures.Erdos272
