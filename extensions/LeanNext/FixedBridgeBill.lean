module

public import LeanNext.FixedBridgeThird

/-!
The fixed-pair comparison in Proposition lg:high of paper/tex/large.tex,
retaining the third grid in the joint cover. A near label need only
meet the old graded price. Away from this set we use any improved
private-triple rate certified for the actual cardinalities.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridgeBill
open Finset TriplePrice WorstPoint CoverGraph
open FixedBridge (tall)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n k j q e : ℕ} {c x : ℤ} {W Y : Block}

def spare (n j : ℕ) :=
  LargeHeightPrimeShort.spare n j - capacity j ((n-1)/3)/4

def funded (F : Family) (j : ℕ) :=
  (ordinary F).card + (longProgressions F j 2).card + (longProgressions F j 3).card

theorem regular_price (w : Witness F n c W) (r : Second F c x Y)
    (hj : 4 ≤ j) (room : 3*j ≤ n) (height : j ≤ Y.card) :
    (regular F).card ≤ funded F j + spare n j := by
  have short : (smallProgressions F j).card ≤
      if j = 4 then 3 else LargeHeightCap.triples j := by
    split
    next eq => subst j; exact HighAvoid.regular_three w r height
    rw [LargeHeightCap.triples_eq]
    exact r.short_regular w height (WitnessSplit.second_le w r)
  let D := Icc 2 ((n-1)/(j-1))
  have two : 2 ∈ D := by
    refine mem_Icc.mpr ⟨le_rfl,(Nat.le_div_iff_mul_le (by omega : 0 < j-1)).mpr ?_⟩
    omega
  have three : 3 ∈ D.erase 2 := by
    refine mem_erase.mpr ⟨by decide,mem_Icc.mpr ⟨by decide,
      (Nat.le_div_iff_mul_le (by omega : 0 < j-1)).mpr ?_⟩⟩
    omega
  have rows := regular_split w (by omega : 2 ≤ j)
  have cost : (∑ d ∈ (D.erase 2).erase 3, (longProgressions F j d).card) ≤
      ∑ d ∈ (D.erase 2).erase 3, capacity j ((n-1)/d)/4 := by
    apply sum_le_sum
    intro d hd
    have lo := (mem_Icc.mp (mem_erase.mp (mem_erase.mp hd).2).2).1
    have := step_capacity w (by omega : 2 ≤ j) (by omega : 0 < d)
    omega
  rw [← sum_erase_add D _ two,← sum_erase_add (D.erase 2) _ three] at rows
  rw [funded,spare,LargeHeightPrimeShort.spare,LargeHeightShort.raw,
    LargeHeightShort.long_sum,
    ← sum_erase_add D (fun d => capacity j ((n-1)/d)/4) two,
    ← sum_erase_add (D.erase 2) (fun d => capacity j ((n-1)/d)/4) three]
  omega

def demand (n j : ℕ) :=
  UnequalHigh.pairCount (n-1)+n+(n-1)/4-spare n j-(n-2)

theorem required (w : Witness F n c W) (r : Second F c x Y)
    (hj : 4 ≤ j) (room : 3*j ≤ n) (cut : j ≤ Y.card) (hk : k ≤ Y.card)
    (over : szabo n < F.card) :
    demand n j ≤ funded F j + (tall F c k).card := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (show 3 ≤ Y.card by omega)
  have split := w.divide
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [eq] at split
  have reg := regular_price w r hj room cut
  have count := FixedBridge.enough w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  rw [demand,UnequalHigh.pair_eq]
  unfold LargeHeightRoot.rooted at count
  unfold szabo at over
  omega

def passes (n j q e : ℕ) : Bool :=
  decide (216*(q*demand n j) > FixedBridgeThird.budget n q + 216*e)

theorem paid (w : Witness F n c W) (r : Second F c x Y)
    (hj : 4 ≤ j) (room : 3*j ≤ n) (cut : j ≤ Y.card) (hk : k ≤ Y.card)
    (bill : q*(tall F c k).card ≤
      (∑ X ∈ tall F c k, (privateSet X).card) + e)
    (ok : passes n j q e = true) : F.card ≤ szabo n := by
  by_contra! over
  have low := Nat.mul_le_mul_left q (required w r hj room cut hk over)
  rw [mul_add,funded] at low
  have line := FixedBridgeThird.pack w.good w.inside (by omega)
    (show longProgressions F j 2 ⊆ byStep (regular F) 2 from filter_subset ..)
    (show longProgressions F j 3 ⊆ byStep (regular F) 3 from filter_subset ..) q
  have cost := bill.trans
    (Nat.add_le_add_right (sum_le_sum_of_subset (FixedBridge.sub F c k)) _)
  have strict := of_decide_eq_true ok
  omega

def charge (n k q : ℕ) :=
  LargeHeightLookup.rebate n k +
    (q - LargeHeightLookup.price k) * LargeHeightCap.nearCount n k

theorem graded (hf : Good F) (hb : Inside n F) (hu : n ≤ 299) (lo : 10 ≤ k)
    (bad : ∀ X ∈ F, ¬ AP X) (big : ∀ X ∈ F, k ≤ X.card)
    (full : ∀ X ∈ F, ¬ LargeClose.Near k X → q ≤ (privateSet X).card) :
    q*F.card ≤ (∑ X ∈ F, (privateSet X).card) + charge n k q := by
  let G := F.filter (LargeClose.Near k)
  let H := F.filter (fun X => ¬ LargeClose.Near k X)
  have sub : G ⊆ F := filter_subset ..
  have first := LargeHeightAnyCost.family (hf.sub sub) (hb.sub sub) hu lo
    (fun X h => bad X (sub h)) (fun X h => big X (sub h))
  have bound : G.card ≤ LargeHeightCap.nearCount n k := by
    rw [LargeHeightCap.nearCount,ADFinal.total_eq]
    exact LargeLabels.multiplicity hf hb lo
  have second : (∑ _X ∈ H, q) ≤ ∑ X ∈ H, (privateSet X).card := by
    exact sum_le_sum (fun X h => full X (mem_filter.mp h).1 (mem_filter.mp h).2)
  rw [sum_const,smul_eq_mul,mul_comm] at second
  have split : G.card + H.card = F.card := card_filter_add_card_filter_not _
  have mass : (∑ X ∈ G, (privateSet X).card) + (∑ X ∈ H, (privateSet X).card) =
      ∑ X ∈ F, (privateSet X).card := sum_filter_add_sum_filter_not ..
  let p := LargeHeightAnyExact.high k
  have extra := Nat.mul_le_mul_left (q-p) bound
  have part := Nat.mul_le_mul_right G.card (show q ≤ p+(q-p) by omega)
  rw [add_mul] at part
  rw [← split,mul_add,charge,LargeHeightLookup.rebate_eq,LargeHeightLookup.price_eq]
  change p*G.card ≤ _ at first
  change _ ≤ _ + (LargeHeightAnyCost.correction n k +
    (q-p)*LargeHeightCap.nearCount n k)
  omega

theorem checked (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hj : 4 ≤ j) (room : 3*j ≤ n) (cut : j ≤ Y.card)
    (lo : 10 ≤ k) (hk : k ≤ Y.card)
    (ok : passes n j (LargeHeightLookup.price k) (LargeHeightLookup.rebate n k) = true) :
    F.card ≤ szabo n := by
  have bill := LargeHeightAnyCost.family (w.good.sub (FixedBridge.sub F c k))
    (w.inside.sub (FixedBridge.sub F c k)) hu lo (FixedBridge.bad F c k)
    (FixedBridge.large w r hk)
  rw [LargeHeightLookup.price_eq,LargeHeightLookup.rebate_eq] at ok
  exact paid w r hj room cut hk bill ok

end
end Conjectures.Erdos272.Middle.FixedBridgeBill
