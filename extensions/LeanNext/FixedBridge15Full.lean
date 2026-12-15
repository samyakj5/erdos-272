module

public import LeanNext.FixedBridge15Bill

/-!
Proposition lg:high at threshold fifteen. Include the full classes
of steps one, two and three in the supported rows. For all other
steps use the short fixed-pair table below length fifteen and
the separate long interval capacities above it.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge15Full
open Finset TriplePrice WorstPoint CoverGraph ShortBound
open FixedBridge (tall)
open FixedBridge15Local (More)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n q a : ℕ} {F : Family} {W Y : Block} {c x : ℤ}

def backed (F : Family) :=
  (ordinary F).card + (byStep (regular F) 2).card + (byStep (regular F) 3).card

theorem regular_price (w : Witness F n c W) (r : Second F c x Y)
    (hn : 185 ≤ n) (hu : n ≤ 299) (hk : 15 ≤ Y.card) :
    (regular F).card + 179 ≤ backed F + FixedBridgeBill.spare n 15 := by
  let B := ordinary F ∪ (byStep (regular F) 2 ∪ byStep (regular F) 3)
  let H := (smallProgressions F 15).filter fun S => 4 ≤ step S
  let V := (regular F).filter fun S => 15 ≤ S.card ∧ 4 ≤ step S
  let D := Icc 2 ((n-1)/(15-1))
  have rows : (regular F).card ≤ (B ∪ H).card + V.card := by
    apply count_union
    intro S hS
    by_cases low : 4 ≤ step S
    · rcases lt_or_ge S.card 15 with hl|hl
      · exact .inl (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hS,hl⟩,low⟩))
      exact .inr (mem_filter.mpr ⟨hS,hl,low⟩)
    apply Or.inl
    apply mem_union_left
    have hp := (mem_regular.mp hS).2.1.line.pos
    rcases (show step S = 1 ∨ step S = 2 ∨ step S = 3 by omega) with u|u|u
    · exact mem_union_left _ (mem_byStep.mpr ⟨hS,u⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_byStep.mpr ⟨hS,u⟩))
    exact mem_union_right _ (mem_union_right _ (mem_byStep.mpr ⟨hS,u⟩))
  have long : V.card ≤ ∑ d ∈ (D.erase 2).erase 3, (longProgressions F 15 d).card := by
    apply count_cover
    intro S hS
    obtain ⟨hS,hl,hp⟩ := mem_filter.mp hS
    have ht := ((mem_regular.mp hS).2.1.line.bounds (w.inside (regular_sub _ hS))).2.2
    have hv : step S ≤ (n-1)/(15-1) := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 15-1)).mpr
      rw [Nat.mul_comm]
      have := Nat.mul_le_mul_right (step S) (Nat.sub_le_sub_right hl 1)
      omega
    exact ⟨step S,mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,hv⟩⟩⟩,
      mem_filter.mpr ⟨mem_byStep.mpr ⟨hS,rfl⟩,hl⟩⟩
  have charge : (∑ d ∈ (D.erase 2).erase 3, (longProgressions F 15 d).card) ≤
      ∑ d ∈ (D.erase 2).erase 3, capacity 15 ((n-1)/d)/4 := by
    apply sum_le_sum
    intro d hd
    have lo := (mem_Icc.mp (mem_erase.mp (mem_erase.mp hd).2).2).1
    have := step_capacity w (by decide : 2 ≤ 15) (by omega : 0 < d)
    omega
  have two : 2 ∈ D := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have three : 3 ∈ D.erase 2 := mem_erase.mpr ⟨by decide,mem_Icc.mpr ⟨by decide,by omega⟩⟩
  have short : H.card ≤ 276 := ShortPairSixteen.rest15 w r hk hu
  have low : B.card ≤ backed F := by
    unfold B backed
    rw [add_assoc]
    exact (card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _)
  have used := card_union_le B H
  rw [FixedBridgeBill.spare,LargeHeightPrimeShort.spare,LargeHeightShort.raw,
    LargeHeightShort.long_sum,
    ← sum_erase_add D (fun d => capacity 15 ((n-1)/d)/4) two,
    ← sum_erase_add (D.erase 2) (fun d => capacity 15 ((n-1)/d)/4) three,
    ite_eq_right (by decide : ¬ (15:ℕ) = 4),
    show LargeHeightCap.triples 15 = 455 by decide +kernel]
  omega

def demand (n : ℕ) :=
  UnequalHigh.pairCount (n-1)+n+(n-1)/4+179-FixedBridgeBill.spare n 15-(n-2)

theorem required (w : Witness F n c W) (r : Second F c x Y)
    (hn : 185 ≤ n) (hu : n ≤ 299) (hk : 15 ≤ Y.card) (over : szabo n < F.card) :
    demand n ≤ backed F + (tall F c 15).card := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (show 3 ≤ Y.card by omega)
  have split := w.divide
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [eq] at split
  have reg := regular_price w r hn hu hk
  have count := FixedBridge.enough w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  rw [demand,UnequalHigh.pair_eq]
  unfold LargeHeightRoot.rooted at count
  unfold szabo at over
  omega

def row (n q a : ℕ) :=
  decide (216*(q*demand n) >
    FixedBridgeThird.budget n q + 216*FixedBridge15Bill.cost n q a (FixedBridgeTiers.reduced n 15))

theorem checked (more : More q) (lowq : 91 ≤ q) (limit : q ≤ 141)
    (w : Witness F n c W) (r : Second F c x Y) (hn : 185 ≤ n)
    (hu : n ≤ 299) (hk : 15 ≤ Y.card) (ok : row n q a = true)
    (count : W.card ≤ 21 → (near (tall F c 15) 1).card ≤ a) :
    F.card ≤ szabo n := by
  by_contra! over
  have top : W.card ≤ 21 := by
    by_contra! high
    have fee : LargeHeightFastComplete.limit Y.card ≤ W.card := by
      rw [LargeHeightFastComplete.limit,ite_eq_left (show 10 ≤ Y.card by omega)]
      omega
    exact over.not_ge (LargeHeightFastComplete.uniform w r (by omega) hu (by omega) fee
      (HeightConclusion.height w over))
  have need := Nat.mul_le_mul_left q (required w r hn hu hk over)
  rw [mul_add,backed] at need
  have sub := FixedBridge.sub F c 15
  have bad := FixedBridge.bad F c 15
  have big := FixedBridge.large w r hk
  have thin := FixedBridgeTiers.thin w top (by decide : 6 ≤ 15) sub bad big
  have bill := FixedBridge15Bill.charge more limit lowq (w.good.sub sub) (w.inside.sub sub)
    hu bad big (count top) thin
  have aux := bill.trans (Nat.add_le_add_right (sum_le_sum_of_subset sub) _)
  change q*(tall F c 15).card ≤ (∑ X ∈ F, (privateSet X).card) + _ at aux
  have support := FixedBridgeThird.pack w.good w.inside (by omega)
    (show byStep (regular F) 2 ⊆ byStep (regular F) 2 from Subset.rfl)
    (show byStep (regular F) 3 ⊆ byStep (regular F) 3 from Subset.rfl) q
  have strict := of_decide_eq_true ok
  omega

def direct (n q : ℕ) := row n q (FixedBridgeTiers.total n 15)

theorem ready (more : More q) (lowq : 91 ≤ q) (limit : q ≤ 141)
    (w : Witness F n c W) (r : Second F c x Y) (hn : 185 ≤ n)
    (hu : n ≤ 299) (hk : 15 ≤ Y.card) (ok : direct n q = true) :
    F.card ≤ szabo n :=
  checked more lowq limit w r hn hu hk ok (fun top => FixedBridgeTiers.family w top
    (by decide : 6 ≤ 15) (FixedBridge.sub F c 15) (FixedBridge.bad F c 15)
      (FixedBridge.large w r hk))

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem start : scan (fun i => direct (185+i) 98) 33 = true := by decide +kernel

theorem early (w : Witness F n c W) (r : Second F c x Y) (hn : 185 ≤ n)
    (hu : n ≤ 217) (hk : 15 ≤ Y.card) : F.card ≤ szabo n :=
  ready FixedBridge15Local.first (by decide) (by decide) w r hn (by omega) hk
    (scan_block (f := fun t => direct t 98) (start := 185) (len := 33) start hn (by omega))

end
end Conjectures.Erdos272.Middle.FixedBridge15Full
