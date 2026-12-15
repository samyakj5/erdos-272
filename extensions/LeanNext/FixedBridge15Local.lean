module

public import LeanNext.FixedBridge15Two
public import LeanNext.FixedBridge16Local

/-!
The local estimate at cutoff fifteen. The denominator estimate gives
a first unconditional price for three or more omissions. Improvements
for that single case can enter the family estimate via the same
interface, retaining the two-integral and half-integral discounts.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge15Local
open Finset TriplePrice CloseRows ShortBound
open HeightSixteenLabels (Broad)
open HeightFifteenHalfLabel (Half)
open scoped BigOperators Classical
noncomputable section

variable {n q : ℕ} {X P : Block} {G : Family}

def More (q : ℕ) : Prop :=
  ∀ ⦃X P : Block⦄, Longest X P → X.card = 15 → P.card+3 ≤ X.card →
    X ⊆ board 299 → 90 ≤ (privateSet X).card ∧
      (¬Broad 11 X → q ≤ (privateSet X).card)

theorem first : More 98 := by
  intro X P hp size rest _
  have price : 98 ≤ (privateSet X).card := by
    by_cases r : X.card = P.card+3
    · have pay := LargeHeightRate.charged hp rest (by decide : 2 ≤ 9) (by omega)
        (.inr (by omega))
      rw [size,← LargeHeightRate.evaluate_eq (a:=9) 15 3 (by decide) (by decide)] at pay
      exact (show 98 ≤ LargeHeightRate.evaluate 15 3 9 (15-9) by decide +kernel).trans pay
    have pay := LargeHeightRate.charged hp (by omega : P.card+4 ≤ X.card)
      (by decide : 2 ≤ 10) (by omega) (.inl (by omega))
    rw [size,← LargeHeightRate.evaluate_eq (a:=10) 15 4 (by decide) (by decide)] at pay
    exact (show 98 ≤ LargeHeightRate.evaluate 15 4 10 (15-10) by decide +kernel).trans pay
  exact ⟨by omega,fun _ => price⟩

private theorem larger (hp : Longest X P) (size : 16 ≤ X.card)
    (gap : P.card+2 ≤ X.card) (boardX : X ⊆ board 299) :
    90 ≤ (privateSet X).card ∧ (¬Broad 11 X → 144 ≤ (privateSet X).card) := by
  by_cases big : 17 ≤ X.card
  · have paid := LargeHeightSeventeen.sharp hp gap boardX big
    refine ⟨by split at paid <;> omega,?_⟩
    intro miss
    rw [ite_eq_right (show ¬HeightSeventeenLabels.Near X from fun h =>
      miss (HeightSixteenLabels.near_lift (by decide) (by decide : 11 ≤ 15) h))] at paid
    omega
  have eq : X.card = 16 := by omega
  by_cases two : X.card = P.card+2
  · have paid := LargeHeightSixteen.both hp two eq boardX
    refine ⟨by split at paid <;> omega,?_⟩
    intro miss
    rw [ite_eq_right (show ¬HeightSixteenLabels.GapNearAt 14 X from fun h =>
      miss (HeightSixteenLabels.gap_lift (by decide) (by decide : 11 ≤ 14) h))] at paid
    omega
  obtain ⟨base,above⟩ := GramBridge.sixteen hp eq (by omega)
  exact ⟨by omega,fun miss => above fun h =>
    miss (HeightSixteenLabels.near_lift (by decide) (by decide : 11 ≤ 13) h)⟩

theorem large (more : More q) (limit : q ≤ 141) (bad : ¬f X ≤ 1)
    (size : 15 ≤ X.card) (boardX : X ⊆ board 299) :
    q ≤ (privateSet X).card + (if Broad 11 X then q-90 else 0) +
      (if Half X then q-134 else 0) := by
  have hp := core_longest (card_pos.mp (show 0 < X.card by omega))
  have gap : (core X).card+2 ≤ X.card := by
    have := core_card X
    unfold f at bad
    omega
  by_cases big : 16 ≤ X.card
  · obtain ⟨base,pay⟩ := larger hp big gap boardX
    by_cases mark : Broad 11 X
    · rw [ite_eq_left mark]
      omega
    have := pay mark
    omega
  have eq : X.card = 15 := by omega
  by_cases two : X.card = (core X).card+2
  · have paid := FixedBridge15Two.bound hp hp.ap.line (by omega) two boardX
    split_ifs at paid ⊢ <;> omega
  obtain ⟨base,pay⟩ := more hp eq (by omega) boardX
  by_cases mark : Broad 11 X
  · rw [ite_eq_left mark]
    omega
  have := pay mark
  omega

def bill (n q : ℕ) :=
  (q-90)*LargeHeightCap.nearCount n 12 + (q-134)*LargeHeightCap.nearCount n 28

theorem several (more : More q) (limit : q ≤ 141) (hf : Good G)
    (hb : Inside n G) (hu : n ≤ 299) (sz : ∀ X ∈ G, 15 ≤ X.card)
    (bad : ∀ X ∈ G, ¬f X ≤ 1) :
    q*G.card ≤ FixedBridgeOne17.mass G + bill n q := by
  have one (X : Block) (hx : X ∈ G) :
      q ≤ (privateSet X).card + (if Broad 11 X then q-90 else 0) +
        (if Half X then q-134 else 0) := by
    apply large more limit (bad X hx) (sz X hx)
    intro z hz
    have := mem_board.mp (hb hx hz)
    exact mem_board.mpr ⟨this.1,by omega⟩
  have total := sum_le_sum one
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,sum_add_distrib,
    ← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_comm _ (q-90),mul_comm _ (q-134),add_assoc] at total
  exact total.trans (Nat.add_le_add_left (Nat.add_le_add
    (Nat.mul_le_mul_left _ (HeightSixteenLabels.broad_bound hf hb 11))
    (Nat.mul_le_mul_left _ (HeightFifteenHalfLabel.strong_bound hf hb))) _)

end
end Conjectures.Erdos272.Middle.FixedBridge15Local
