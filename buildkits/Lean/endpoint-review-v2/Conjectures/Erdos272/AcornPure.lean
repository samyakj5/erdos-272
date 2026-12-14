module

public import Conjectures.Erdos272.AcornPrice

/-! The same extra payment for a rooted grid without any avoiding interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid.Refined.Acorn
variable {v c n b : ℕ} {M A R X : Block}

set_option maxHeartbeats 800000 in
theorem bill_any {h f : ℕ} (hw : Works ((h:ℚ)/100) (f-20*(c:ℚ)-168))
    (hp : Check b h c) (hn : n ≤ b) (hu : n ≤ 999) (hl : 3 ≤ n)
    (h6 : DenseSix M) (h6a : Six A) (h6r : Six R) (h6x : Six X)
    (hM : Thin n M) (hA : Thin n A) (hR : Thin n R) (hX : Thin n X)
    (hm : Shifted M) (ha : Shifted A) (hr : Shifted R) (hx : Shifted X)
    (hs : X ⊆ R) (q : ℕ) (hi' : A.card+R.card ≤ M.card+X.card)
    (hc : (q:ℚ) ≤ volume M.card A.card R.card X.card/4+3/2*M.card+X.card+9/4) :
    22*q ≤ 20*supply M A R X + f := by
  have hh := charged hl hs hM hA hR
  have hv := lower_six h6 h6a h6r h6x hX hs
  have hd := upper_sum hu hm ha hr hx hs (by omega)
  obtain ⟨hh',hc'⟩ := hp.sound hn
  have he : 0 ≤ edge M.card ((A.card:ℚ)+R.card) X.card := by
    unfold edge
    linarith only [show (0:ℚ) ≤ M.card from Nat.cast_nonneg _,show (0:ℚ) ≤ A.card from Nat.cast_nonneg _,
      show (0:ℚ) ≤ R.card from Nat.cast_nonneg _,show (0:ℚ) ≤ X.card from Nat.cast_nonneg _]
  have hk := mul_le_mul_of_nonneg_left hh' he
  have hc'' : ((fine n).card:ℚ) ≤ c := by exact_mod_cast hc'
  have ha' : (A.card:ℚ)+R.card ≤ (M.card:ℚ)+X.card := by
    exact_mod_cast hi'
  have hq := pricing (v:=supply M A R X) hw (Nat.cast_nonneg _) (span hs A) ha' hc
    (by unfold bill at hh; linarith only [hh,hv,hd,hk,hc''])
  exact_mod_cast hq

set_option maxHeartbeats 1000000 in
theorem pure {U : Pool} {l r : ℕ} (hg : Grid U l r) (hn : 3 ≤ n) (hu : n ≤ 999)
    (hm : l+r ≤ n) :
    22*U.card ≤ 20*(bills U l r).card + 16500 := by
  have hz : Thin n (∅ : Block) := by
    simpa using (ioc_thin (n:=n) (by decide : (0:ℤ) < 1) (by omega : (1:ℤ) ≤ n))
  have hs : Six (∅ : Block) := by
    simpa using (ioc_six (1:ℤ) (1:ℤ))
  have hw : Shifted (∅ : Block) := by
    simpa using (ioc_shifted (1:ℤ) (1:ℤ))
  have bound : ((box l r).card:ℚ) ≤ volume (marks l r).card 0 0 0 / 4 +
      3/2*(marks l r).card + 0 + 9/4 := by
    rw [card_box,marks_card]
    unfold volume
    push_cast
    nlinarith [sq_nonneg ((l:ℚ)-r)]
  have ha := bill_any (f:=16500) (h:=220) (c:=168) really_works stats1 hu hu hn (marks_six l r) hs hs hs
    (marks_thin hm) hz hz hz (marks_shifted l r) hw hw hw (Subset.rfl) (box l r).card
    (by simp) (by simpa using bound)
  have he : supply (marks l r) ∅ ∅ ∅ = (prim l r).card := by
    simp [supply,touching,sift,prim]
  rw [he] at ha
  have hu' := hg.refill
  have hc := card_le_card hg.cells
  omega

end ReserveGrid.Refined.Acorn

end
end Conjectures.Erdos272

