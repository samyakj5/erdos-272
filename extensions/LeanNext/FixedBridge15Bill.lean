module

public import LeanNext.FixedBridge15Local
public import LeanNext.FixedBridge16Top

/-!
Section lg:one of large.tex at cutoff fifteen. The 91 pairs of core
terms pay the one-label bill with a seven-unit loss on the doubled
residues, plus an integral correction. Pool all rows with at least
two labels before applying the exceptional placement counts.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge15Bill
open Finset TriplePrice CloseRows ShortBound WorstPoint
open FixedBridge15Local (More bill)
open scoped BigOperators Classical
noncomputable section

variable {n q a b : ℕ} {G F : Family} {W Y : Block} {c x : ℤ}

def integral (n : ℕ) :=
  LargeHeightLookup.rebate n 15 + 6*LargeHeightCap.nearCount n 15

theorem basic (hf : Good G) (hb : Inside n G) (hu : n ≤ 299)
    (cr : ∀ X ∈ G, ¬ AP X) (sz : ∀ X ∈ G, 15 ≤ X.card)
    (fr : ∀ X ∈ G, f X ≤ 1) :
    84*G.card ≤ FixedBridgeOne17.mass G + integral n := by
  let A := G.filter (LargeClose.Near 15)
  let D := G.filter fun X => ¬ LargeClose.Near 15 X
  have sub : A ⊆ G := filter_subset ..
  have extra : A.card ≤ LargeHeightCap.nearCount n 15 := by
    rw [LargeHeightCap.nearCount,ADFinal.total_eq]
    exact LargeLabels.multiplicity hf hb (by decide : 10 ≤ 15)
  have main := LargeHeightAnyCost.family (hf.sub sub) (hb.sub sub)
    hu (by decide : 10 ≤ 15)
    (fun X hx => cr X (sub hx)) (fun X hx => sz X (sub hx))
  rw [← LargeHeightLookup.price_eq,← LargeHeightLookup.rebate_eq,
    show LargeHeightLookup.price 15 = 78 by decide +kernel] at main
  change 78*A.card ≤ FixedBridgeOne17.mass A + _ at main
  have price (X : Block) (hx : X ∈ D) : 84 ≤ (privateSet X).card := by
    obtain ⟨inG,out⟩ := mem_filter.mp hx
    have size := sz X inG
    have ne := card_pos.mp (show 0 < X.card by omega)
    have low := card_pos.mpr (fringe_ne ne (cr X inG))
    have high : (fringe X).card ≤ 1 := fr X inG
    have one : X.card = (core X).card + 1 := by
      have := core_card X
      omega
    exact (show 84 ≤ ((15:ℕ)-1).choose 2 - (15-1)/2 by decide).trans
      (LargeLabel.individual_sharp (core_longest ne) one (by decide : 10 ≤ 15) size out)
  have direct := sum_le_sum price
  rw [sum_const,smul_eq_mul,mul_comm] at direct
  change 84*D.card ≤ FixedBridgeOne17.mass D at direct
  have count : A.card + D.card = G.card := card_filter_add_card_filter_not _
  have rest : FixedBridgeOne17.mass A + FixedBridgeOne17.mass D = FixedBridgeOne17.mass G := FixedBridgeOne17.pair_sum G (LargeClose.Near 15)
  unfold integral
  omega

def cost (n q a b : ℕ) := (q-91)*a + 7*b + integral n + bill n q

theorem charge (more : More q) (limit : q ≤ 141) (lowq : 91 ≤ q)
    (hf : Good G) (hb : Inside n G) (hu : n ≤ 299)
    (cr : ∀ X ∈ G, ¬ AP X) (sz : ∀ X ∈ G, 15 ≤ X.card)
    (all : (near G 1).card ≤ a)
    (low : (near (G.filter (FixedBridgeDoubled.cheap 15)) 1).card ≤ b) :
    q*G.card ≤ FixedBridgeOne17.mass G + cost n q a b := by
  let A := near G 1
  let D := G.filter fun X => ¬ f X ≤ 1
  let C := A.filter (FixedBridgeDoubled.cheap 15)
  let R := A.filter fun X => ¬ FixedBridgeDoubled.cheap 15 X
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
  have strong := FixedBridge15Local.several more limit (hf.sub only) (hb.sub only) hu
    (fun X hx => sz X (only hx)) (fun _ hx => (mem_filter.mp hx).2)
  have full (X : Block) (hx : X ∈ R) : 91 ≤ (privateSet X).card :=
    (show 91 ≤ ((15:ℕ)-1).choose 2 by decide).trans (le_of_not_gt (mem_filter.mp hx).2)
  have many := sum_le_sum full
  rw [sum_const,smul_eq_mul,mul_comm] at many
  change 91*R.card ≤ FixedBridgeOne17.mass R at many
  change A.card ≤ a at all
  have count : C.card + R.card = A.card := card_filter_add_card_filter_not _
  have nums : A.card + D.card = G.card := card_filter_add_card_filter_not _
  have rest : FixedBridgeOne17.mass C + FixedBridgeOne17.mass R = FixedBridgeOne17.mass A := FixedBridgeOne17.pair_sum A (FixedBridgeDoubled.cheap 15)
  have comb : FixedBridgeOne17.mass A + FixedBridgeOne17.mass D = FixedBridgeOne17.mass G := FixedBridgeOne17.pair_sum G (fun X => f X ≤ 1)
  have add := Nat.mul_le_mul_left (q-91) all
  have eq : (q-91)*A.card + 91*A.card = q*A.card := by
    rw [← add_mul,Nat.sub_add_cancel lowq]
  rw [← nums,mul_add,cost]
  omega

def row (n q : ℕ) := FixedBridgeBill.passes n 15 q
  (cost n q (FixedBridgeTiers.total n 15) (FixedBridgeTiers.reduced n 15))

theorem checked (more : More q) (lowq : 91 ≤ q) (limit : q ≤ 141)
    (w : Witness F n c W) (r : Second F c x Y) (hn : 100 ≤ n)
    (hu : n ≤ 299) (hk : 15 ≤ Y.card) (ok : row n q = true) :
    F.card ≤ szabo n := by
  by_cases top : W.card ≤ 21
  · have sub := FixedBridge.sub F c 15
    have bad := FixedBridge.bad F c 15
    have big := FixedBridge.large w r hk
    have count := FixedBridgeTiers.family w top (by decide : 6 ≤ 15) sub bad big
    have thin := FixedBridgeTiers.thin w top (by decide : 6 ≤ 15) sub bad big
    have localCost := charge more limit lowq (w.good.sub sub) (w.inside.sub sub) hu bad big count thin
    exact FixedBridgeBill.paid w r (by decide : 4 ≤ 15) (by omega) hk hk localCost ok
  by_contra! bad
  have high : LargeHeightFastComplete.limit Y.card ≤ W.card := by
    rw [LargeHeightFastComplete.limit,ite_eq_left (show 10 ≤ Y.card by omega)]
    omega
  exact bad.not_ge (LargeHeightFastComplete.uniform w r hn hu (by omega) high
    (HeightConclusion.height w bad))

end
end Conjectures.Erdos272.Middle.FixedBridge15Bill
