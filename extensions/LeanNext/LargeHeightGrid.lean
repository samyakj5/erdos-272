module

public import LeanNext.LargeHeightLine
public import LeanNext.LargeHeightFrame

/-!
Equation lg:tariff-formula in paper/tex/large.tex on an ordinary or
compressed grid. Clip the supporting width to the actual board
length. No lower bound on the number of cells is required.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightGrid
open Finset Holes TriplePrice
open HighTariff (m0 missing)
open scoped BigOperators Classical
noncomputable section

variable {F A B : Family} {p : ℤ} {n s w b : ℕ}

def cap (b s : ℕ) :=
  let z := min b (s+3)
  s*m0 z + LargeHeightCap.triples (z-s) - LargeHeightCap.triples z

/-- At multiplier w−2 the general supporting line pays for the
next width up to one unit. The extra unit of multiplier pays this
last unit because there is then at least one extra interval cell. -/
private theorem rise (low : w ≤ s+1) :
    s*m0 w + w.choose 2 ≤ s*m0 (w+1) := by
  by_cases small : w < 3
  · obtain rfl|rfl|rfl : w = 0 ∨ w = 1 ∨ w = 2 := by omega
    · change s*0+0 ≤ s*0; omega
    · change s*0+0 ≤ s*0; omega
    · change s*0+1 ≤ s*1; omega
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, w = t+2 := ⟨w-2,by omega⟩
  have price := LargeHeightLine.width (t+2) t
  rw [show t+2-t = 2 by omega,show (2 : ℕ).choose 3 = 0 by decide,
    show (t+3).choose 3 = (t+2).choose 2 + (t+2).choose 3 from Nat.choose_succ_succ (t+2) 2]
    at price
  have big : 3 ≤ (t+2).choose 2 := Nat.choose_le_choose 2 (by omega : 3 ≤ t+2)
  have step : m0 (t+2)+1 ≤ m0 (t+3) := by
    by_contra! h
    have := Nat.mul_le_mul_left t (show m0 (t+3) ≤ m0 (t+2) by omega)
    omega
  have extra := Nat.mul_le_mul_left (s-t) step
  rw [Nat.mul_add,Nat.mul_one] at extra
  have split (i : ℕ) : t*i + (s-t)*i = s*i := by
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : t ≤ s)]
  have left := split (m0 (t+2))
  have right := split (m0 (t+3))
  rw [show t+2+1=t+3 by omega]
  omega

theorem clipped (room : w ≤ b) (s : ℕ) :
    s*m0 w + (w-s).choose 3 ≤ w.choose 3 + cap b s := by
  simp only [cap,LargeHeightCap.triples_eq]
  by_cases full : s+3 ≤ b
  · rw [min_eq_right full,show s+3-s = 3 by omega,Nat.choose_self]
    have := LargeHeightLine.width w s
    omega
  have climb (k : ℕ) (hk : w ≤ k) (top : k ≤ s+2) :
      s*m0 w + k.choose 3 ≤ s*m0 k + w.choose 3 := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have prev := ih (by omega)
      have one := rise (by omega : k ≤ s+1)
      rw [show (k+1).choose 3 = k.choose 2 + k.choose 3 from Nat.choose_succ_succ k 2]
      omega
  have := climb b room (by omega)
  have zero : (w-s).choose 3 = 0 := by
    obtain h|h|h : w-s = 0 ∨ w-s = 1 ∨ w-s = 2 := by omega
    all_goals rw [h]; decide
  rw [min_eq_left (by omega : b ≤ s+3),zero]
  omega

theorem account (hb : Inside n A) :
    (missing A (board n)).card + (LargeHeightFrame.intervals A).card = n.choose 3 := by
  have sub : LargeHeightFrame.intervals A ⊆ powersetCard 3 (board n) := by
    intro T ht
    obtain ⟨I,hi,hs⟩ := mem_biUnion.mp ht
    obtain ⟨inside,size⟩ := mem_powersetCard.mp hs
    exact mem_powersetCard.mpr ⟨inside.trans (hb hi),size⟩
  have diff : missing A (board n) = powersetCard 3 (board n) \ LargeHeightFrame.intervals A := by
    ext T
    by_cases sz : T.card = 3 <;> simp [missing,LargeHeightFrame.intervals,sz]
  rw [diff,card_sdiff_add_card_eq_card sub,card_powersetCard,card_board]

theorem bill (atlas : Atlas b A p) (large : ∀ I ∈ A, 3 ≤ I.card) (s : ℕ) :
    s*A.card ≤ (LargeHeightFrame.intervals A).card + cap b s := by
  by_cases ne : A.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
    exact Nat.zero_le _
  have room := card_le_card atlas.sub
  rw [card_board] at room
  have covered := account atlas.inside
  have price := HighTariff.tariff atlas ne large s
  have endpt := clipped room s
  omega

theorem pack (hf : Good F) (hb : Inside n F) (sub : A ∪ B ⊆ F)
    (ap : ∀ I ∈ A ∪ B, AP I) :
    (∑ X ∈ F, (privateSet X).card) + (LargeHeightFrame.intervals A ∪ LargeHeightFrame.intervals B).card ≤ n.choose 3 := by
  have first := HighTariff.private_missing hf hb sub ap
  have whole := account (hb.sub sub)
  have add : LargeHeightFrame.intervals A ∪ LargeHeightFrame.intervals B ⊆ LargeHeightFrame.intervals (A ∪ B) := by
    intro T ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨I,hi,hI⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨I,mem_union_left _ hi,hI⟩
    obtain ⟨I,hi,hI⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨I,mem_union_right _ hi,hI⟩
  exact (Nat.add_le_add first (card_le_card add)).trans_eq whole

end
end Conjectures.Erdos272.Middle.LargeHeightGrid
