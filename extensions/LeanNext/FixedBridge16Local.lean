module

public import LeanNext.FixedBridgeOne17
public import LeanNext.LargeHeightSeventeen
public import LeanNext.LargeHeightSixteen
public import LeanNext.GramBridgeSixteen

/-!
Section lg:local of paper/tex/large.tex, private prices at cutoff 16.
The shortfalls for two labels, three labels and larger members use
one common on-grid placement count. At a single label, keep a
105-unit price outside the deficient doubled residues.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge16Local
open Finset TriplePrice CloseRows ShortBound WorstPoint
open HeightSixteenLabels (Broad)
open scoped Classical BigOperators
noncomputable section

variable {n a b : ℕ} {G F : Family} {X B : Block} {c : ℤ}

theorem large (bad : ¬ f X ≤ 1) (size : 16 ≤ X.card) (boardX : X ⊆ board 299) :
    144 ≤ (privateSet X).card + (if Broad 13 X then 34 else 0) := by
  have hp := core_longest (card_pos.mp (show 0 < X.card by omega))
  have gap : (core X).card+2 ≤ X.card := by
    have := core_card X
    unfold f at bad
    omega
  by_cases big : 17 ≤ X.card
  · have paid := LargeHeightSeventeen.sharp hp gap boardX big
    by_cases mark : HeightSeventeenLabels.Near X
    · rw [ite_eq_left mark] at paid
      rw [ite_eq_left (HeightSixteenLabels.from15 mark)]
      omega
    rw [ite_eq_right mark] at paid
    omega
  have eq : X.card = 16 := by omega
  by_cases two : X.card = (core X).card+2
  · have paid := LargeHeightSixteen.both hp two eq boardX
    by_cases mark : HeightSixteenLabels.GapNearAt 14 X
    · rw [ite_eq_left mark] at paid
      rw [ite_eq_left (HeightSixteenLabels.from14 mark)]
      exact paid
    rw [ite_eq_right mark] at paid
    omega
  obtain ⟨base,above⟩ := GramBridge.sixteen hp eq (by omega)
  split
  · omega
  next miss =>
    exact (above (fun hx => miss (HeightSixteenLabels.from13 hx))).trans (Nat.le_add_right ..)

theorem several (hf : Good G) (hb : Inside n G) (hu : n ≤ 299)
    (sz : ∀ X ∈ G, 16 ≤ X.card) (more : ∀ X ∈ G, ¬ f X ≤ 1) :
    144*G.card ≤ FixedBridgeOne17.mass G + 34*LargeHeightCap.nearCount n 14 := by
  have one (X : Block) (hx : X ∈ G) :
      144 ≤ (privateSet X).card + (if Broad 13 X then 34 else 0) := by
    apply large (more X hx) (sz X hx)
    intro z hz
    have := mem_board.mp (hb hx hz)
    exact mem_board.mpr ⟨this.1,by omega⟩
  have total := sum_le_sum one
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,← sum_filter,
    sum_const,smul_eq_mul,mul_comm _ 34] at total
  exact total.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (HeightSixteenLabels.broad_bound hf hb 13)) _)

def integral (n : ℕ) :=
  LargeHeightLookup.rebate n 16 + 8*LargeHeightCap.nearCount n 16

theorem basic (hf : Good G) (hb : Inside n G) (hu : n ≤ 299)
    (cr : ∀ X ∈ G, ¬ AP X) (sz : ∀ X ∈ G, 16 ≤ X.card)
    (fr : ∀ X ∈ G, f X ≤ 1) :
    98*G.card ≤ FixedBridgeOne17.mass G + integral n := by
  let A := G.filter (LargeClose.Near 16)
  let D := G.filter fun X => ¬ LargeClose.Near 16 X
  have sub : A ⊆ G := filter_subset ..
  have extra : A.card ≤ LargeHeightCap.nearCount n 16 := by
    rw [LargeHeightCap.nearCount,ADFinal.total_eq]
    exact LargeLabels.multiplicity hf hb (by decide : 10 ≤ 16)
  have main := LargeHeightAnyCost.family (hf.sub sub) (hb.sub sub)
    hu (by decide : 10 ≤ 16)
    (fun X hx => cr X (sub hx)) (fun X hx => sz X (sub hx))
  rw [← LargeHeightLookup.price_eq,← LargeHeightLookup.rebate_eq,
    show LargeHeightLookup.price 16 = 90 by decide +kernel] at main
  change 90*A.card ≤ FixedBridgeOne17.mass A + _ at main
  have price (X : Block) (hx : X ∈ D) : 98 ≤ (privateSet X).card := by
    obtain ⟨inG,out⟩ := mem_filter.mp hx
    have size := sz X inG
    have ne := card_pos.mp (show 0 < X.card by omega)
    have low := card_pos.mpr (fringe_ne ne (cr X inG))
    have high : (fringe X).card ≤ 1 := fr X inG
    have one : X.card = (core X).card + 1 := by
      have := core_card X
      omega
    exact (show 98 ≤ ((16:ℕ)-1).choose 2 - (16-1)/2 by decide).trans
      (LargeLabel.individual_sharp (core_longest ne) one (by decide : 10 ≤ 16) size out)
  have direct := sum_le_sum price
  rw [sum_const,smul_eq_mul,mul_comm] at direct
  change 98*D.card ≤ FixedBridgeOne17.mass D at direct
  have count : A.card + D.card = G.card := card_filter_add_card_filter_not _
  have rest : FixedBridgeOne17.mass A + FixedBridgeOne17.mass D = FixedBridgeOne17.mass G :=
    FixedBridgeOne17.pair_sum G (LargeClose.Near 16)
  unfold integral
  omega

def cost (n a b : ℕ) :=
  39*a + 7*b + integral n + 34*LargeHeightCap.nearCount n 14

theorem charge (hf : Good G) (hb : Inside n G) (hu : n ≤ 299)
    (cr : ∀ X ∈ G, ¬ AP X) (sz : ∀ X ∈ G, 16 ≤ X.card)
    (all : (near G 1).card ≤ a)
    (low : (near (G.filter (FixedBridgeDoubled.cheap 16)) 1).card ≤ b) :
    144*G.card ≤ FixedBridgeOne17.mass G + cost n a b := by
  let A := near G 1
  let D := G.filter fun X => ¬ f X ≤ 1
  let C := A.filter (FixedBridgeDoubled.cheap 16)
  let R := A.filter fun X => ¬ FixedBridgeDoubled.cheap 16 X
  have inc : C ⊆ A := filter_subset ..
  have part : A ⊆ G := filter_subset ..
  have only : D ⊆ G := filter_subset ..
  have subset : C ⊆ G := inc.trans part
  have poor : C.card ≤ b := by
    refine le_trans (card_le_card ?_) low
    intro X hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨subset hx,(mem_filter.mp hx).2⟩,
      (mem_filter.mp (inc hx)).2⟩
  have weak := basic (hf.sub subset) (hb.sub subset) hu
    (fun X hx => cr X (subset hx)) (fun X hx => sz X (subset hx))
    (fun _ hx => (mem_filter.mp (inc hx)).2)
  have strong := several (hf.sub only) (hb.sub only) hu
    (fun X hx => sz X (only hx)) (fun _ hx => (mem_filter.mp hx).2)
  have full (X : Block) (hx : X ∈ R) : 105 ≤ (privateSet X).card :=
    (show 105 ≤ ((16:ℕ)-1).choose 2 by decide).trans (le_of_not_gt (mem_filter.mp hx).2)
  have many := sum_le_sum full
  rw [sum_const,smul_eq_mul,mul_comm] at many
  change 105*R.card ≤ FixedBridgeOne17.mass R at many
  change A.card ≤ a at all
  have count : C.card + R.card = A.card := card_filter_add_card_filter_not _
  have nums : A.card + D.card = G.card := card_filter_add_card_filter_not _
  have rest : FixedBridgeOne17.mass C + FixedBridgeOne17.mass R = FixedBridgeOne17.mass A :=
    FixedBridgeOne17.pair_sum A (FixedBridgeDoubled.cheap 16)
  have comb : FixedBridgeOne17.mass A + FixedBridgeOne17.mass D = FixedBridgeOne17.mass G :=
    FixedBridgeOne17.pair_sum G (fun X => f X ≤ 1)
  unfold cost
  omega

end
end Conjectures.Erdos272.Middle.FixedBridge16Local
