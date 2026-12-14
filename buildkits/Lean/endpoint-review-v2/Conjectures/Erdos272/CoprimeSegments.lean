module

public import Conjectures.Erdos272.CoprimeCount
public import Conjectures.Erdos272.CoprimeError

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane
open Finset
noncomputable section
open scoped Classical


variable {n i j k l : ℕ}

theorem product_lower (hc : Checked n) (h : i ≤ j) (g : k ≤ l)
    (hj : j ≤ n) (hl : l ≤ n) :
    rho*(seg i j).card*(seg k l).card - 3/5*((seg i j).card+(seg k l).card:ℚ) - 84/5 ≤
      (tally (seg i j) (seg k l):ℚ) := by
  have hi := h.trans hj
  have hk := g.trans hl
  have h1 := low hc hj hl
  have h2 := low hc hi hk
  have h3 := high hc hi hl
  have h4 := high hc hj hk
  have h5 := mul_nonneg (show 0 ≤ cr j-cr i+3/5 by linarith [cr_le hc hi,cr_nn j])
    (sub_nonneg.mpr (show (k:ℚ) ≤ l by exact_mod_cast g))
  have h6 := mul_nonneg (show 0 ≤ cr l-cr k+3/5 by linarith [cr_le hc hk,cr_nn l])
    (sub_nonneg.mpr (show (i:ℚ) ≤ j by exact_mod_cast h))
  rw [corners h g,seg_count h,seg_count g]
  unfold estimate at *
  linarith only [h1,h2,h3,h4,h5,h6]

theorem pairs_lower (hc : Checked n) (h : i ≤ j) (hj : j ≤ n) :
    rho/2*(seg i j).card^2 - 3/5*(seg i j).card - 47/5 ≤
      ((sift (pairs (seg i j))).card:ℚ) := by
  have h1 := product_lower hc h h hj hj
  rw [pair_count] at h1
  push_cast at h1
  have h2 : ((diag (seg i j)).card:ℚ) ≤ 2 := by exact_mod_cast diag_le _
  linarith only [h1,h2]

theorem terminal_lower (hc : Checked n) (h : i ≤ j) (g : j ≤ k)
    (hi : 1 ≤ i) (hk : k ≤ n) :
    rho/2*(2*(seg i k).card*(seg j k).card-(seg j k).card^2) - 3/5*(seg i k).card - 63/5 ≤
      ((sift (touching (seg i k) (seg j k))).card:ℚ) := by
  have hj := g.trans hk
  have h' := h.trans hj
  have e := terminal h g hi
  have symm (a b : ℕ) : pref a b = pref b a := tally_swap ..
  rw [corners (h.trans g) (h.trans g),corners h h,symm k i,symm j i] at e
  have h1 := low hc hk hk
  have h2 := high hc hj hj
  have h3 := high hc h' hk
  have h4 := low hc h' hj
  have h5 := mul_nonneg (cr_nn k) (sub_nonneg.mpr
    (show (i:ℚ) ≤ k by exact_mod_cast h.trans g))
  have h6 := mul_nonneg (sub_nonneg.mpr (cr_le hc hj)) (sub_nonneg.mpr
    (show (i:ℚ) ≤ j by exact_mod_cast h))
  have h7 := mul_nonneg (sub_nonneg.mpr (cr_le hc h')) (sub_nonneg.mpr
    (show (j:ℚ) ≤ k by exact_mod_cast g))
  rw [seg_count (h.trans g),seg_count g]
  unfold estimate at *
  linarith only [h1,h2,h3,h4,h5,h6,h7,e]

end
end Conjectures.Erdos272.ReserveGrid.Plane

