module

public import LeanNext.FixedBridgeDoubled
public import LeanNext.LargeHeightLabelTable

/-!
Section lg:one of paper/tex/large.tex at threshold seventeen. Pay
the one-label rows at 120, with an eight-unit loss only on doubled
residues. Within these residues the exceptional integral labels
receive the separate graded rebate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridgeOne17
open Finset TriplePrice CloseRows ShortBound WorstPoint
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {n : ℕ} {c : ℤ} {X B : Block}

def mass (G : Family) := ∑ X ∈ G, (privateSet X).card

theorem pair_sum (G : Family) (D : Block → Prop) [DecidablePred D] :
    mass (G.filter D) + mass (G.filter fun X => ¬ D X) = mass G := by
  unfold mass
  exact sum_filter_add_sum_filter_not ..

def integral (n : ℕ) :=
  LargeHeightLabelTable.rebate n 17 + 6*LargeHeightCap.nearCount n 17

theorem basic (hf : Good G) (hb : Inside n G) (hu : n ≤ 299)
    (cr : ∀ X ∈ G, ¬ AP X) (sz : ∀ X ∈ G, 17 ≤ X.card)
    (fr : ∀ X ∈ G, f X ≤ 1) :
    112*G.card ≤ mass G + integral n := by
  let A := G.filter (LargeClose.Near 17)
  let D := G.filter fun X => ¬ LargeClose.Near 17 X
  have sub : A ⊆ G := filter_subset ..
  have extra : A.card ≤ LargeHeightCap.nearCount n 17 := by
    rw [LargeHeightCap.nearCount,ADFinal.total_eq]
    exact LargeLabels.multiplicity hf hb (by decide : 10 ≤ 17)
  have main := LargeHeightLabelPrice.family (hf.sub sub) (hb.sub sub)
    hu (by decide : 17 ≤ 17) (by decide : 17 ≤ 37)
    (fun X hx => cr X (sub hx)) (fun X hx => sz X (sub hx))
  rw [show LargeHeightLabelPrice.high 17 = 106 by decide +kernel] at main
  change 106*A.card ≤ mass A + _ at main
  have price (X : Block) (hx : X ∈ D) : 112 ≤ (privateSet X).card := by
    obtain ⟨inG,out⟩ := mem_filter.mp hx
    have size := sz X inG
    have ne := card_pos.mp (show 0 < X.card by omega)
    have low := card_pos.mpr (fringe_ne ne (cr X inG))
    have high : (fringe X).card ≤ 1 := fr X inG
    have one : X.card = (core X).card + 1 := by
      have := core_card X
      omega
    exact (show 112 ≤ ((17:ℕ)-1).choose 2 - (17-1)/2 by decide).trans
      (LargeLabel.individual_sharp (core_longest ne) one (by decide : 10 ≤ 17) size out)
  have direct := sum_le_sum price
  rw [sum_const,smul_eq_mul,mul_comm] at direct
  change 112*D.card ≤ mass D at direct
  have count : A.card + D.card = G.card := card_filter_add_card_filter_not _
  have rest : mass A + mass D = mass G := pair_sum G (LargeClose.Near 17)
  rw [integral,LargeHeightLabelTable.rebate_eq n (by decide : 17 ≤ 17) (by decide : 17 ≤ 37)]
  omega

def cost (n : ℕ) :=
  24*SevenBridge.raw n 17 21 + 8*FixedBridgeDoubled.total n 17 21 + integral n

theorem singles (w : Witness F n c B) (hu : n ≤ 299) (top : B.card ≤ 21)
    (sub : G ⊆ F) (cr : ∀ X ∈ G, ¬ AP X) (sz : ∀ X ∈ G, 17 ≤ X.card)
    (fr : ∀ X ∈ G, f X ≤ 1) : 144*G.card ≤ mass G + cost n := by
  have all : G.card ≤ SevenBridge.raw n 17 21 := by
    have raw := SevenBridge.family w (by decide : 6 ≤ 17) sub cr sz
    have kept : G ⊆ near G 1 := fun X hx => mem_filter.mpr ⟨hx,fr X hx⟩
    refine (card_le_card kept).trans (raw.trans ?_)
    unfold SevenBridge.raw
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  let C := G.filter (FixedBridgeDoubled.cheap 17)
  let R := G.filter fun X => ¬ FixedBridgeDoubled.cheap 17 X
  have inc : C ⊆ G := filter_subset ..
  have low : C.card ≤ FixedBridgeDoubled.total n 17 21 := by
    have slim := FixedBridgeDoubled.family w (by decide : 6 ≤ 17) (inc.trans sub)
      (fun X hx => cr X (inc hx)) (fun X hx => sz X (inc hx))
      (fun _ hx => (mem_filter.mp hx).2)
    have kept : C ⊆ near C 1 := fun X hx => mem_filter.mpr ⟨hx,fr X (inc hx)⟩
    refine (card_le_card kept).trans (slim.trans ?_)
    rw [FixedBridgeDoubled.total,FixedBridgeDoubled.total,ADFinal.total_eq,ADFinal.total_eq]
    apply sum_le_sum
    intro i _
    unfold FixedBridgeDoubled.cost
    omega
  have weak := basic (w.good.sub (inc.trans sub)) (w.inside.sub (inc.trans sub)) hu
    (fun X hx => cr X (inc hx)) (fun X hx => sz X (inc hx)) (fun X hx => fr X (inc hx))
  have full (X : Block) (hx : X ∈ R) : 120 ≤ (privateSet X).card :=
    (show 120 ≤ ((17:ℕ)-1).choose 2 by decide).trans (le_of_not_gt (mem_filter.mp hx).2)
  have many := sum_le_sum full
  rw [sum_const,smul_eq_mul,mul_comm] at many
  change 120*R.card ≤ mass R at many
  have count : C.card + R.card = G.card := card_filter_add_card_filter_not _
  have rest : mass C + mass R = mass G := pair_sum G (FixedBridgeDoubled.cheap 17)
  unfold cost
  omega

end
end Conjectures.Erdos272.Middle.FixedBridgeOne17
