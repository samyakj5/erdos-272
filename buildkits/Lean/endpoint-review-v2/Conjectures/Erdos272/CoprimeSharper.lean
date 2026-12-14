module

public import Conjectures.Erdos272.CoprimeExtreme

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane
open Finset
noncomputable section
open scoped Classical


variable {n l r : ℕ}

theorem root_lower (hc : Checked n) (h : l+r ≤ n) :
    rho/2*(marks l r).card^2 - 1 ≤
      ((sift (pairs (marks l r))).card:ℚ) := by
  have hl : l ≤ n := by omega
  have hr : r ≤ n := by omega
  have e : (tally (marks l r) (marks l r):ℚ) = (pref l l:ℚ)+pref r l+(pref l r+pref r r) := by
    rw [add_marks,tally_swap (seg 0 l),tally_swap (seg 0 r),add_marks,add_marks]
    unfold pref
    push_cast
    rfl
  have h2 : ((diag (marks l r)).card:ℚ) ≤ 2 := by exact_mod_cast diag_le _
  rw [pair_count] at e
  push_cast at e
  rw [marks_card]
  push_cast
  linarith only [h2,e,base hc hl hl,base hc hr hr,base hc hl hr,base hc hr hl]

variable {i j q s u p f : ℕ} {M A R X : Block}

def Strong (M A R X : Block) : Prop :=
  rho/2*volume M.card A.card R.card X.card -
    3/5*((A.card:ℚ)+R.card+X.card) - 152/5 ≤ (supply M A R X:ℚ)

theorem strong (hc : Checked n) (hw : l+r ≤ n) (h : i ≤ j) (g : q ≤ s) (t : s ≤ u)
    (hq : 1 ≤ q) (hj : j ≤ n) (hu : u ≤ n) :
    Strong (marks l r) (seg i j) (seg q u) (seg s u) := by
  have h1 := product_lower hc h t hj hu
  have h2 := terminal_lower hc g t hq hu
  have h3 := root_lower hc hw
  unfold tally at h1
  unfold Strong supply volume
  rw [Nat.cast_add,Nat.cast_add]
  linarith only [h1,h2,h3]

theorem vacant (hc : Checked n) (h : i ≤ j) (g : q ≤ u)
    (hj : j ≤ n) (hu : u ≤ n) :
    rho/2*((seg i j).card+(seg q u).card:ℚ)^2 - 6/5*((seg i j).card+(seg q u).card:ℚ) -
      178/5 ≤ (supply (seg i j) (seg i j) (seg q u) (seg q u):ℚ) := by
  have h1 := product_lower hc h g hj hu
  have h2 := pairs_lower hc h hj
  have h3 := pairs_lower hc g hu
  have he : touching (seg q u) (seg q u) = pairs (seg q u) := by
    ext e
    simp only [mem_touching,mem_pairs]
    tauto
  unfold tally at h1
  unfold supply
  rw [he,Nat.cast_add,Nat.cast_add]
  linarith only [h1,h2,h3]

theorem vacant_price (hp : Eligible p f)
    (hb : rho/2*(A.card+R.card:ℚ)^2 - 6/5*(A.card+R.card:ℚ) - 178/5 ≤
        (supply A A R R:ℚ)) :
    p*((A.card+1)*(R.card+1)) ≤ 20*supply A A R R + f := by
  have h1 := parabola hp (A.card+R.card:ℚ)
  unfold rate at h1
  have h2 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg ((A.card:ℚ)-R.card))
  have he : (p:ℚ)*((A.card+1:ℚ)*(R.card+1:ℚ)) ≤ 20*supply A A R R + f := by
    linarith only [hb,h1,h2]
  exact_mod_cast he

set_option maxHeartbeats 750000 in
theorem strong_price {w : ℕ} (hp : Eligible p f) (hs : Strong M A R X) (hx : X ⊆ R)
    (h1 : l+A.card+w ≤ M.card) (h2 : R.card ≤ w+X.card) :
    p*((l+1)*w+(A.card+1)*(R.card+1)) ≤ 20*supply M A R X + f := by
  have h1' : (l:ℚ)+A.card+w ≤ M.card := by exact_mod_cast h1
  have h2' : (R.card:ℚ) ≤ (w:ℚ)+X.card := by exact_mod_cast h2
  have hb' : (X.card:ℚ) ≤ R.card := by exact_mod_cast card_le_card hx
  have hh := charge hp (Nat.cast_nonneg l) (Nat.cast_nonneg A.card)
    (sub_nonneg.mpr hb') (Nat.cast_nonneg X.card) (sub_le_iff_le_add.mpr h2')
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) h1' 2)
    (show 0 ≤ rho by unfold rho; norm_num)
  unfold expense volume at hh
  unfold Strong volume at hs
  have he : (p:ℚ)*((l+1:ℚ)*w+(A.card+1:ℚ)*(R.card+1:ℚ)) ≤ 20*supply M A R X + f := by
    linarith only [hs,hh,h3]
  exact_mod_cast he

theorem root_price {U : Pool} (hg : Grid U l r) (hc : Checked n) (hm : l+r ≤ n) :
    22*U.card ≤ 20*(bills U l r).card + 1665 := by
  have h1 := parabola elig22 ((l:ℚ)+r)
  have h2 := root_lower hc hm
  have he : (sift (pairs (marks l r))).card = (prim l r).card := rfl
  rw [he,marks_card] at h2
  unfold rate at h1
  push_cast at h1 h2
  have ht : 22*((box l r).card:ℚ) ≤ 20*(prim l r).card+1665 := by
    rw [card_box]
    push_cast
    linarith only [h1,h2,sq_nonneg ((l:ℚ)-r),
      show (0:ℚ) ≤ l from Nat.cast_nonneg _,show (0:ℚ) ≤ r from Nat.cast_nonneg _]
  have hv : 22*(box l r).card ≤ 20*(prim l r).card+1665 := by exact_mod_cast ht
  have hu' := hg.refill
  have hh := card_le_card hg.cells
  omega

end
end Conjectures.Erdos272.ReserveGrid.Plane

