module

public import LeanNext.ADThirdLedger
public import LeanNext.ADTripleBlock

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two and
eq:pairs-budget. When the first two obstruction steps are insufficient,
add a third reserve, including the overlap and exception corrections.
If an obstruction step is absent we charge no visitor fee for it. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADThirdReserve
open Finset WorstPoint ReserveGrid PairAggregate StarNegative CoverGraph UnequalHigh
open ADDepth (Valid flagged rate)
open ADSeries (outside outside_obstruction)
open ADDepthCharge (Can expense pay extra base slot limit)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n d g k M z : ℕ} {c u : ℤ} {C : ℕ → ℕ}

def enough (n i j z fee : ℕ) :=
  23*fee + 10*upper n (Nat.lcm i j) ≤ 10*(low n i + low n j) + z

instance (n i j z fee : ℕ) : Decidable (enough n i j z fee) := by
  unfold enough
  infer_instance

def fits (n g z : ℕ) (pay : ℕ → ℕ) : Prop :=
  ∀ i ∈ Icc 2 g, 23*pay i ≤ 10*low n i + z ∧
    ∀ j ∈ Icc (i+1) g, enough n i j z (pay i + pay j) ∧
      ∀ t ∈ Icc (j+1) g,
        let fee := pay i + pay j + ∑ d ∈ Icc t g, pay d
        enough n i j z fee ∨
          23*fee + 10*ADTripleBlock.spill n i j t ≤ 10*(low n i + low n j + low n t) + z

instance (n g z : ℕ) (pay : ℕ → ℕ) : Decidable (fits n g z pay) := by
  unfold fits
  infer_instance

set_option maxHeartbeats 1200000 in
theorem scaled (w : Witness F n c W) {pay : ℕ → ℕ}
    (cap : ∀ d ∈ outside F c g, countAt F c d ≤ pay d) (test : fits n g z pay) :
    ∃ B : Finset ℕ, B ⊆ outside F c g ∧ Witnessed F c B ∧ 115*(∑ i ∈ outside F c g, countAt F c i) +
      100*quota n c B ≤ 100*(blockPool n c B).card + 5*z := by
  let A := outside F c g
  have witnessed (B : Finset ℕ) (hs : B ⊆ A) : Witnessed F c B :=
    fun _ h => (outside_obstruction (hs h)).2.2
  by_cases he : A.Nonempty
  case neg =>
    refine ⟨∅,empty_subset _, witnessed _ (empty_subset _), ?_⟩
    have empty : outside F c g = ∅ := not_nonempty_iff_eq_empty.mp he
    rw [empty,sum_empty,mul_zero,no_quota (d := 2) (empty_subset _) n c,mul_zero,add_zero]
    exact Nat.zero_le _
  obtain ⟨i,hi,least⟩ := exists_min_image A id he
  obtain ⟨two,six,_⟩ := outside_obstruction hi
  obtain ⟨single,both⟩ := test i (mem_Icc.mpr ⟨two,six⟩)
  have pos : 0 < i := by omega
  have first := cap i hi
  by_cases more : (A.erase i).Nonempty
  case neg =>
    have one : ({i} : Finset ℕ) ⊆ {i,i+1} := singleton_subset_iff.mpr (by simp)
    refine ⟨{i},singleton_subset_iff.mpr hi,witnessed _ (singleton_subset_iff.mpr hi),?_⟩
    have eq : (∑ d ∈ A, countAt F c d) = countAt F c i := by
      rw [← add_sum_erase _ _ hi,not_nonempty_iff_eq_empty.mp more,sum_empty,Nat.add_zero]
    rw [eq,no_quota one n c]
    have near := lower_zone w.point pos
    have pool1 : (pairs (zone n c i)).card ≤ (blockPool n c {i}).card :=
      card_le_card (zone_pool (by simp))
    omega
  obtain ⟨j,hj,nextLeast⟩ := exists_min_image (A.erase i) id more
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  have lt : i < j := lt_of_le_of_ne (least j mem) ne.symm
  have six' := (outside_obstruction mem).2.1
  have sub : ({i,j} : Finset ℕ) ⊆ A := insert_subset hi (singleton_subset_iff.mpr mem)
  obtain ⟨twoBill,threeBill⟩ := both j (mem_Icc.mpr ⟨lt,six'⟩)
  have second := cap j mem
  have sum : (∑ d ∈ outside F c g, countAt F c d) =
      countAt F c i + (countAt F c j + ∑ d ∈ (A.erase i).erase j, countAt F c d) := by
    rw [add_sum_erase _ _ hj,add_sum_erase _ _ hi]
  have pair (cost : enough n i j z (∑ d ∈ outside F c g, countAt F c d)) :
      115*(∑ d ∈ outside F c g, countAt F c d) + 100*quota n c {i,j} ≤
        100*(blockPool n c {i,j}).card + 5*z := by
    rw [ADOuter.free]
    unfold enough at cost
    have := ADOuter.pool w.point pos (show 0 < j by omega)
    omega
  by_cases third : ((A.erase i).erase j).Nonempty
  case neg =>
    refine ⟨{i,j},sub,witnessed _ sub,pair ?_⟩
    rw [sum, not_nonempty_iff_eq_empty.mp third, sum_empty]
    unfold enough at twoBill ⊢
    omega
  obtain ⟨t,ht,lastLeast⟩ := exists_min_image ((A.erase i).erase j) id third
  obtain ⟨nj,hm⟩ := mem_erase.mp ht
  have inc := (mem_erase.mp hm).2
  have jt : j < t := lt_of_le_of_ne (nextLeast t hm) nj.symm
  have bound := (outside_obstruction inc).2.1
  have tail : (A.erase i).erase j ⊆ Icc t g := fun d hd =>
    mem_Icc.mpr ⟨lastLeast d hd,(outside_obstruction
      (mem_erase.mp (mem_erase.mp hd).2).2).2.1⟩
  have total : (∑ d ∈ (A.erase i).erase j, countAt F c d) ≤ ∑ d ∈ Icc t g, pay d := by
    refine le_trans ?_ (sum_le_sum_of_subset tail)
    exact sum_le_sum (fun d hd => cap d (mem_erase.mp (mem_erase.mp hd).2).2)
  have bill := threeBill t (mem_Icc.mpr ⟨jt,bound⟩)
  dsimp only at bill
  rcases bill with paid|paid
  · refine ⟨{i,j},sub,witnessed _ sub,pair ?_⟩
    unfold enough at paid ⊢
    omega
  have sub3 : ({i,j,t} : Finset ℕ) ⊆ A :=
    insert_subset hi (insert_subset mem (singleton_subset_iff.mpr inc))
  refine ⟨{i,j,t},sub3,witnessed _ sub3,?_⟩
  have := ADTripleBlock.pool w.point pos lt jt
  omega

theorem charge (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (hm : 3 ≤ W.card) (room : g ≤ n) (v : Valid F c g k) (can : Can F n c g C)
    (ok : fits n g z (pay n W.card k)) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + (expense C g k n W.card + 5*z) := by
  have cap : ∀ d ∈ outside F c g, countAt F c d ≤ pay n W.card k d := by
    intro i hi
    obtain ⟨interval,miss,_⟩ := mem_filter.mp hi
    obtain ⟨lo,top⟩ := mem_Icc.mp interval
    have off : ¬ flagged k i := fun mark => miss (ADDepth.occupied v top mark).1
    rw [pay,ite_eq_right off]
    exact StarEarly.visit_fee w hm lo
  obtain ⟨B,sub,ho,reserve⟩ := scaled w cap ok
  rw [ADDepthCharge.expense,ADDepthCharge.base,ADFinal.total_eq,ADFinal.total_eq]
  refine ADThirdLedger.aggregateIndexed (ADDepth.rate g k) w room
    (ADDepthCharge.extra C g k n W.card) ho reserve
    (fun _ hd => ADDepthCharge.slot w hr hu hm v can sub ho hd) ?_
  intro i hi
  simp only [ADDepthCharge.extra,ite_eq_right (show ¬ i ≤ g by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w hm (by omega))

def test (C : ℕ → ℕ) (g k n h M : ℕ) : Bool :=
  let e := expense C g k n h
  let z := (limit n h M-e)/5
  ADSharpHigh.test n h (e+5*z) M && decide (fits n g z (pay n h k))

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hu : n ≤ 299) (hm : 4 ≤ W.card)
    (room : g ≤ n) (v : Valid F c g k) (can : Can F n c g C)
    (p : Price ((board n).erase c) (avoidRows F c) M) (cost : 2 ≤ M)
    (ok : test C g k n W.card M = true) : F.card ≤ szabo n := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ADLowerTree.priced_bound w r hk hm
    (charge w hr hu (by omega) room v can ok.2) p cost (ADSharpHigh.test_ok ok.1)

end
end Conjectures.Erdos272.Middle.ADThirdReserve
