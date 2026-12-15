module

public import LeanNext.FixedBridge16
public import LeanNext.ShortPairSixteen
public import LeanNext.ShortPairSupport

/-!
At cutoff sixteen the three auxiliary rectangles give an extra
credit when all three grids are restricted to long rows. Count
all short regular members separately by the fixed-pair comparison
and use the six exclusions of doubled steps for the one-label bill.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge16Price
open Finset TriplePrice WorstPoint CoverGraph ShortBound
open FixedBridge (tall)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {F : Family} {W Y : Block} {c x : ℤ}

def paid (F : Family) :=
  (longProgressions F 16 1).card + (longProgressions F 16 2).card +
    (longProgressions F 16 3).card

theorem cut (w : Witness F n c W) :
    (regular F).card ≤ (longProgressions F 16 1).card + (smallProgressions F 16).card +
      ∑ d ∈ Icc 2 ((n-1)/(16-1)), (longProgressions F 16 d).card := by
  let V := (regular F).filter fun S => 16 ≤ S.card ∧ 2 ≤ step S
  have hs : (regular F).card ≤
      (longProgressions F 16 1 ∪ smallProgressions F 16).card + V.card := by
    apply count_union
    intro S hS
    rcases lt_or_ge S.card 16 with hl|hl
    · exact .inl (mem_union_right _ (mem_filter.mpr ⟨hS,hl⟩))
    by_cases he : step S = 1
    · exact .inl (mem_union_left _ (mem_filter.mpr ⟨mem_byStep.mpr ⟨hS,he⟩,hl⟩))
    have hp := (mem_regular.mp hS).2.1.line.pos
    exact .inr (mem_filter.mpr ⟨hS,hl,by omega⟩)
  refine hs.trans (Nat.add_le_add (card_union_le ..) (count_cover _ ?_))
  intro S hS
  obtain ⟨hS,hl,hp⟩ := mem_filter.mp hS
  have ht := ((mem_regular.mp hS).2.1.line.bounds (w.inside (regular_sub _ hS))).2.2
  have hv : step S ≤ (n-1)/(16-1) := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 16-1)).mpr
    rw [Nat.mul_comm]
    have := Nat.mul_le_mul_right (step S) (Nat.sub_le_sub_right hl 1)
    omega
  exact ⟨step S,mem_Icc.mpr ⟨hp,hv⟩,mem_filter.mpr ⟨mem_byStep.mpr ⟨hS,rfl⟩,hl⟩⟩

theorem regular_price (w : Witness F n c W) (r : Second F c x Y)
    (hn : 285 ≤ n) (hu : n ≤ 299) (hk : 16 ≤ Y.card) :
    (regular F).card + 174 ≤ paid F + FixedBridgeBill.spare n 16 := by
  have short := ShortPairSixteen.bound w r hk hu
  let D := Icc 2 ((n-1)/(16-1))
  have two : 2 ∈ D := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have three : 3 ∈ D.erase 2 := mem_erase.mpr ⟨by decide,mem_Icc.mpr ⟨by decide,by omega⟩⟩
  have rows := cut w
  have cost : (∑ d ∈ (D.erase 2).erase 3, (longProgressions F 16 d).card) ≤
      ∑ d ∈ (D.erase 2).erase 3, capacity 16 ((n-1)/d)/4 := by
    apply sum_le_sum
    intro d hd
    have lo := (mem_Icc.mp (mem_erase.mp (mem_erase.mp hd).2).2).1
    have := step_capacity w (by decide : 2 ≤ 16) (by omega : 0 < d)
    omega
  rw [← sum_erase_add D _ two,← sum_erase_add (D.erase 2) _ three] at rows
  rw [paid,FixedBridgeBill.spare,LargeHeightPrimeShort.spare,LargeHeightShort.raw,
    LargeHeightShort.long_sum,
    ← sum_erase_add D (fun d => capacity 16 ((n-1)/d)/4) two,
    ← sum_erase_add (D.erase 2) (fun d => capacity 16 ((n-1)/d)/4) three,
    ite_eq_right (by decide : ¬ (16:ℕ) = 4),
    show LargeHeightCap.triples 16 = 560 by decide +kernel]
  omega

def demand (n : ℕ) :=
  UnequalHigh.pairCount (n-1)+n+(n-1)/4+174-FixedBridgeBill.spare n 16-(n-2)

theorem required (w : Witness F n c W) (r : Second F c x Y)
    (hn : 285 ≤ n) (hu : n ≤ 299) (hk : 16 ≤ Y.card) (over : szabo n < F.card) :
    demand n ≤ paid F + (tall F c 16).card := by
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

def limit (n : ℕ) := FixedBridgeTiers.total n 16 - 6*(n-12)

def row (n : ℕ) :=
  decide (216*(144*demand n)+7699260 >
    FixedBridgeThird.budget n 144 + 216*FixedBridge16.allowance n (limit n))

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem verified : scan (fun i => row (285+i)) 15 = true := by decide +kernel

theorem check (hn : 285 ≤ n) (hu : n ≤ 299) : row n = true :=
  scan_block (f := row) (start := 285) (len := 15) verified hn (by omega)

theorem conclude (w : Witness F n c W) (r : Second F c x Y)
    (hn : 285 ≤ n) (hu : n ≤ 299) (hk : 16 ≤ Y.card) (top : W.card ≤ 21)
    (raw : (near (tall F c 16) 1).card ≤ limit n) :
    F.card ≤ szabo n := by
  by_contra! over
  have low := required w r hn hu hk over
  rw [paid] at low
  have bill := FixedBridge16.charge w r hu hk top raw
  have cost := bill.trans
    (Nat.add_le_add_right (sum_le_sum_of_subset (FixedBridge.sub F c 16)) _)
  have line := ShortPairSupport.pack w.good w.inside (by omega) hu
  have strict := of_decide_eq_true (check hn hu)
  omega

end
end Conjectures.Erdos272.Middle.FixedBridge16Price
