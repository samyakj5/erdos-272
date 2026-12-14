module

public import LeanNext.ADCoreMissed
public import LeanNext.ADCoreRows

/-! paper/tex/pairs.tex, Proposition prop:pairs-long. Choose a row
maximizing the amount by which it extends the common interval on
both sides. This one choice certifies both a rectangle of absent
rows and a collection of extra missing pairs. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADCoreGeometry
open Finset WorstPoint CoverGraph UnequalOpenings
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B H K : Block} {n p b : ℕ} {c : ℤ}

def depth (H K T : Block) := min (lo H - lo T).toNat (hi T - hi K).toNat

theorem deepest (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b) :
    ∃ r : ℕ, r < p ∧ r < b ∧
      (∀ T ∈ avoids (ordinary F) c, lo H - r ≤ lo T ∨ hi T ≤ hi K + r) ∧
      ∃ J ∈ avoids (ordinary F) c, lo J ≤ lo H - r ∧ hi K + r ≤ hi J := by
  have ne : (avoids (ordinary F) c).Nonempty := ⟨H,f.last⟩
  obtain ⟨J,hJ,top⟩ := exists_max_image _ (depth H K) ne
  let r := depth H K J
  have bounds := f.bounds _ hJ
  have := f.start
  have := f.finish
  have := (mem_board.mp (w.inside (ordinary_sub _ _ hJ) (hi_mem (ordinary_line hJ).ne))).2
  have left : lo J ≤ lo H - r := by unfold r depth; omega
  have right : hi K + r ≤ hi J := by unfold r depth; omega
  refine ⟨r,by omega,by omega,?_,J,hJ,left,right⟩
  intro T hT
  have h : depth H K T ≤ r := top T hT
  unfold depth at h
  omega

theorem parameters (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b) :
    ∃ M : ℕ, (c-1).toNat+p+b+M = n ∧
      (Icc (lo H) (hi K)).card = M+1 ∧
      p+b+B.card-(n-c.toNat)-2 = B.card-(M+1) := by
  have := mem_board.mp w.point
  have := f.room w
  have := f.start
  have := f.finish
  refine ⟨n-(c-1).toNat-p-b,by omega,?_,by omega⟩
  rw [Int.card_Icc]
  omega

theorem simultaneous {M : ℕ} (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (size : (Icc (lo H) (hi K)).card = M+1)
    (shift : p+b+B.card-(n-c.toNat)-2 = B.card-(M+1)) (big : szabo n < F.card) :
    ∃ (a : ℕ) (E : Pool), 0 < a ∧ a ≤ p ∧ a ≤ b ∧ ADCoreDeficit.Extra F n c H K E ∧
      (M+1)/2*(a-1-2) ≤ E.card ∧
      let t := B.card-(M+1)
      let d := t-2*a
      2*(avoids (ordinary F) c).card + t*(t+1) + 2*(p-a)*(b-a) ≤
        2*p*b + d*(d+1) := by
  obtain ⟨r,hp,hb,cut,J,hJ,left,right⟩ := deepest w f
  refine ⟨r+1,_,by omega,hp,hb,ADCoreMissed.extra F n c H K,?_,?_⟩
  · have h := ADCoreMissed.count w f big hJ left right
    rw [size] at h
    simpa only [Nat.add_one_sub_one] using h
  have rect := ADCoreRows.balanced_exact w f hp hb cut
  dsimp only at rect ⊢
  rw [shift,show p-r-1 = p-(r+1) by omega,show b-r-1 = b-(r+1) by omega,
    show B.card-(M+1)-2*r-2 = B.card-(M+1)-2*(r+1) by omega] at rect
  exact rect

end
end Conjectures.Erdos272.Middle.ADCoreGeometry
