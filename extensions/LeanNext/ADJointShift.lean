module

public import LeanNext.ADJointConcrete
public import LeanNext.ADGenericCount

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and Lemma lem:pairs-graph.
Transfer a reduction in the number of crooked avoiding members to the
step-one fee. No other term in the mask budget depends on this fee. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointShift
open Finset WorstPoint ReserveGrid CoverGraph
open ADJointTree (cost)
open ADDepth (Valid)
open ADDepthCharge (Can)
open ADTree (tree feasible advance)
open StarIntervalTable (scan scan_sound scan_block)
open UnequalHigh (exceptional pairCount)
open scoped BigOperators
noncomputable section

variable {F : Family} {W Y : Block} {n h g k M E p t fuel : ℕ} {c u : ℤ}
  {C : ℕ → ℕ → ℕ}

def direct (g k n h : ℕ) := h ≤ 10 ∧ ∃ i ∈ Icc 4 h, ADGenericCount.test g k n h i = true

instance (g k n h : ℕ) : Decidable (direct g k n h) := by unfold direct; infer_instance

def leaf (C : ℕ → ℕ → ℕ) (p n h M g k : ℕ) :=
  decide (direct g k n h) ||
    (decide (h ≤ 10 ∧ 7 ≤ g) && ADJointConcrete.triple (cost C p n h) g k n h M)

def row (C : ℕ → ℕ → ℕ) (p n h M : ℕ) :=
  ADTree.row (cost C p n h) (leaf C p n h M) n h M

theorem compare (C : ℕ → ℕ → ℕ) (h g k : ℕ) (hn : 1 ≤ n) (ht : p ≤ t) :
    ADDepthCharge.expense (cost C t n h) g k n h + p ≤
    ADDepthCharge.expense (cost C p n h) g k n h + t := by
  let fee := fun a => ADDepthCharge.extra (cost C a n h) g k n h
  have one : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl,hn⟩
  have eq : (∑ d ∈ (Icc 1 n).erase 1, fee t d) =
      ∑ d ∈ (Icc 1 n).erase 1, fee p d := by
    refine sum_congr rfl ?_
    intro d hd
    simp only [fee,ADDepthCharge.extra,cost,ite_eq_right (mem_erase.mp hd).1]
  have first : fee t 1 + p ≤ fee p 1 + t := by
    simp only [fee,ADDepthCharge.extra,cost]
    split_ifs <;> omega
  have st := add_sum_erase _ (fee t) one
  have sp := add_sum_erase _ (fee p) one
  rw [ADDepthCharge.expense,ADDepthCharge.expense,ADFinal.total_eq,ADFinal.total_eq]
  unfold fee at eq first st sp
  omega

def Shift (F : Family) (c : ℤ) (n h M p t : ℕ) : Prop :=
  p ≤ t ∧ (p = t ∨
    (115*(avoidRows F c).card + t ≤ 115*(4*M-4) + p ∧
    (n-1).choose 2-h-exceptional n ≤ 2*(n-1-h).choose 2))

theorem finish (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hm : 5 ≤ W.card) (price : Price ((board n).erase c) (avoidRows F c) M)
    (enough : 2 ≤ M) (save : Shift F c n W.card M p t)
    (costs : 100*(crooked (through F c)).card + 115*(regular F).card + p ≤
      100*(n-1).choose 2 + E + t)
    (checks : ADSharpHigh.Checks n W.card E M) : F.card ≤ szabo n := by
  rcases save.2 with eq|⟨cut,useRoot⟩
  · exact ADLowerTree.priced_bound w r hk (by omega) (by omega) price enough checks
  have last := checks.2.2
  rw [max_eq_left useRoot] at last
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have rows := UnequalHigh.partition w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo
  omega

variable (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y) (hk : Y.card = 3)
  (hn : 80 ≤ n) (hu : n ≤ 93) (hm : 5 ≤ W.card)
  (price : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
  (can : ∀ g, 6 ≤ g → g ≤ 10 → Can F n c g (cost C t n W.card))
  (save : Shift F c n W.card M p t)

include w hr r hk hn hu hm price enough can save

set_option maxHeartbeats 1400000 in
private theorem of_paid (lo : 6 ≤ g) (top : g ≤ 10) (v : Valid F c g k)
    (ok : ADTree.paid (cost C p n W.card) (leaf C p n W.card M) n W.card M g k = true) :
    F.card ≤ szabo n := by
  simp only [ADTree.paid,feasible w hr v,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,leaf,direct] at ok
  have cmp := compare C W.card g k (by omega : 1 ≤ n) save.1
  rcases ok with (bill|⟨_,pos,room,i,interval,pass⟩)|done
  · simp only [ADDepthCharge.test,ADDepthCharge.testAt,Bool.and_eq_true,decide_eq_true_eq] at bill
    have hs := ADDepthCharge.charge w hr (by omega) (by omega) (by omega) v (can g lo top) bill.2
    exact finish w r hk hm price enough save (by omega) (ADSharpHigh.test_ok bill.1)
  · obtain ⟨a,b⟩ := mem_Icc.mp interval
    exact ADDepthCount.from_test w hr r hk v pos hm room a b pass
  rcases done with ⟨small,i,interval,pass⟩|⟨_,last⟩
  · obtain ⟨a,b⟩ := mem_Icc.mp interval
    exact ADGenericCount.from_test w hr r hk hn hu v hm small a b pass
  rw [ADJointConcrete.same] at last
  simp only [ADThirdReserve.test,Bool.and_eq_true,decide_eq_true_eq] at last
  have hs := ADThirdReserve.charge w hr (by omega) (by omega) (by omega) v (can g lo top) last.2
  exact finish w r hk hm price enough save (by omega) (ADSharpHigh.test_ok last.1)

theorem of_tree (lo : 6 ≤ g) (top : g+fuel ≤ 10)
    (bound : k < 2^(g-1)+1) (v : Valid F c g k)
    (ok : tree (cost C p n W.card) (leaf C p n W.card M) n W.card M fuel g k = true) : F.card ≤ szabo n := by
  induction fuel generalizing k g with
  | zero =>
    rw [tree] at ok
    exact of_paid w hr r hk hn hu hm price enough can save lo (by omega) v ok
  | succ f ih =>
    rw [tree,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with done|⟨a,b⟩
    · exact of_paid w hr r hk hn hu hm price enough can save lo (by omega) v done
    rcases advance (by omega) bound v with ⟨hi,vi⟩|⟨hi,vi⟩
    · exact ih (by omega : 6 ≤ g+1) (by omega) hi vi a
    exact ih (by omega : 6 ≤ g+1) (by omega) hi vi b

theorem of_row (ok : row C p n W.card M = true) : F.card ≤ szabo n := by
  obtain ⟨k,hk',v⟩ := ADDepth.classify F c 6
  exact of_tree w hr r hk hn hu hm price enough can save (by decide : 6 ≤ 6)
    (by decide : 6+4 ≤ 10) hk' v (scan_sound ok hk')

end
end Conjectures.Erdos272.Middle.ADJointShift
