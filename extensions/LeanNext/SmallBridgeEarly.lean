module

public import LeanNext.SmallBridgeFine

/-! Extend the second-size deficit requirement to the earlier boards
without changing any of the prices. The only new numerical check is
for the reserve on the first ten steps. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeEarly
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open LargeHeightAnySharp (throughRate)
open SmallBridgeZones (price total total_eq visit_price)
open SmallBridgeExtend (rowOK fit activeSet outsideSet outside_obstruction double_extended
  pair_quota amount outlay aggregateAt fees)
open SmallBridgeFirst (mixed_price through_price Charge)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {W Y : Block} {n d : ℕ} {c x : ℤ} {B : Finset ℕ}

section
set_option maxRecDepth 4000
set_option maxHeartbeats 120000000

theorem rows_checked : ∀ i ∈ range 60, rowOK (160+i) := by decide +kernel

end

theorem parameters (hl : 160 ≤ n) (hu : n ≤ 219) :
    ∀ i, 2 ≤ i → i ≤ 10 → fit n i := by
  have ok := rows_checked (n-160) (mem_range.mpr (by omega))
  rw [show 160+(n-160) = n by omega] at ok
  obtain ⟨h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := ok
  intro i lo hi
  interval_cases i <;> assumption


private theorem charge {A : Finset ℕ} (w : Witness F n c W)
    (hm : 16 ≤ W.card) (hs : A ⊆ outsideSet F c)
    (start : ∀ i ∈ A, d ≤ i) : (∑ i ∈ A, countAt F c i) ≤ total n d 11 := by
  have range' (i : ℕ) (hi : i ∈ A) := mem_Icc.mp (mem_filter.mp (hs hi)).1
  rw [total_eq]
  refine (sum_le_sum fun i hi => visit_price w hm (range' i hi).1).trans ?_
  exact sum_le_sum_of_subset (show A ⊆ Ico d 11 from fun i hi =>
    mem_Ico.mpr ⟨start i hi, Nat.lt_succ_of_le (range' i hi).2⟩)

set_option maxHeartbeats 2000000 in
theorem reserve_outside (w : Witness F n c W) (hl : 160 ≤ n) (hu : n ≤ 219)
    (hm : 16 ≤ W.card) :
    ∃ B : Finset ℕ, Witnessed F c B ∧ quota n c B = 0 ∧
      115 * (∑ i ∈ outsideSet F c, countAt F c i) ≤
        100 * (blockPool n c B).card := by
  let A := outsideSet F c
  by_cases he : A.Nonempty
  case neg =>
    refine ⟨∅, fun _ h => (notMem_empty _ h).elim, no_quota (d := 2) (empty_subset _) n c, ?_⟩
    have empty : outsideSet F c = ∅ := not_nonempty_iff_eq_empty.mp he
    rw [empty, sum_empty, mul_zero]
    exact Nat.zero_le _
  obtain ⟨i,hi,least⟩ := exists_min_image A id he
  have start (j : ℕ) (hj : j ∈ A) : i ≤ j := least j hj
  obtain ⟨two,six,_⟩ := outside_obstruction hi
  obtain ⟨single,one,twoStep⟩ := parameters hl hu i two six
  have witnessed (B : Finset ℕ) (hs : B ⊆ A) : Witnessed F c B :=
    fun _ h => (outside_obstruction (hs h)).2.2
  have pos : 0 < i := by omega
  have after (j : ℕ) (hj : j ∈ A.erase i) : i < j := by
    have := start j (mem_erase.mp hj).2
    have := (mem_erase.mp hj).1
    omega
  have pay (j : ℕ) (low : ∀ u ∈ A.erase i, j ≤ u) :
      (∑ u ∈ outsideSet F c, countAt F c u) ≤ price n i + total n j 11 := by
    have rest := charge w hm (erase_subset i A) low
    have full := Nat.add_le_add (visit_price w hm pos) rest
    rw [add_sum_erase _ _ hi] at full
    exact full
  by_cases skip : ∀ j ∈ A.erase i, i+3 ≤ j
  · have sub : ({i} : Finset ℕ) ⊆ {i,i+1} := singleton_subset_iff.mpr (by simp)
    refine ⟨{i}, witnessed _ (singleton_subset_iff.mpr hi), no_quota sub n c, ?_⟩
    have visits := pay _ skip
    have lowBound := lower_zone w.point pos
    have zoneBound : (pairs (zone n c i)).card ≤ (blockPool n c {i}).card :=
      card_le_card (zone_pool (by simp))
    omega
  push Not at skip
  obtain ⟨u,hu',lt⟩ := skip
  obtain ⟨j,hj,minimal⟩ := exists_min_image (A.erase i) id ⟨u,hu'⟩
  have jl := after j hj
  have ju : j < i+3 := (show j ≤ u from minimal u hu').trans_lt lt
  have hs : ({i,j} : Finset ℕ) ⊆ A :=
    insert_subset hi (singleton_subset_iff.mpr (mem_erase.mp hj).2)
  refine ⟨{i,j}, witnessed _ hs, pair_quota Subset.rfl n c, ?_⟩
  have visits := pay j (fun t ht => minimal t ht)
  have link := double_extended w.point pos (by omega : 0 < j)
  obtain h|h : j = i+1 ∨ j = i+2 := by omega
  all_goals subst j; omega


private theorem extra_one (hn : 160 ≤ n) (hh : d ≤ 27) :
    6000 ≤ LargeHeightAnySharp.extra n d true 1 := by
  simp only [LargeHeightAnySharp.extra,Nat.div_one,ite_eq_left (by decide : (1:ℕ) ≤ 6),
    true_and,ite_eq_left (show d ≤ n-1 by omega),LargeHeightAnySharp.ceiling,
    ite_eq_right (show ¬ n-1 ≤ 69 by omega),ite_eq_right (show ¬ n-1 ≤ 112 by omega),
    ADMultiGate.flat (show 12 ≤ n-1 by omega),StarEarly.fee,capacity,
    ite_eq_right (show ¬ n-1+1 < d by omega),ite_eq_left (show 2*d ≤ n-1+4 by omega)]
  have a := Nat.pow_le_pow_left (show 160 ≤ n-1+2 by omega) 2
  have b := Nat.mul_le_mul (show 2*d ≤ 54 by omega) (show d-1 ≤ 26 by omega)
  omega

theorem first_slot (w : Witness F n c W) (hr : Right F c) (hn : 160 ≤ n) (hu : n ≤ 219)
    (hm : 16 ≤ W.card) (hh : W.card ≤ 27) (B : Finset ℕ) (hd : 0 < d) {flag : Bool}
    (mark : flag = true ↔ (StarEarly.active F c).Nonempty) :
    SmallBridgeFirst.Plus (throughRate flag) F n c B d
      (if d ∈ StarEarly.active F c then LargeHeightAnySharp.extra n W.card flag d else 0) := by
  by_cases eq : d = 1
  case neg =>
    obtain ⟨R,sub,label,pay⟩ := SmallBridgeReserve.slot w hr (by omega) hm B hd mark
    refine ⟨R,sub,label,?_⟩
    rw [ite_eq_right eq,ite_eq_right eq,add_zero,add_zero]
    exact pay
  subst d
  have both := visitors_roots F c 1
  change (roots F c 1).card + (visitors F c 1).card = (ordinary F).card at both
  by_cases act : 1 ∈ StarEarly.active F c
  · have fixed := extra_one hn hh
    obtain ⟨R,sub,label,pay⟩ := mixed_price w hr (by omega) B act
    refine ⟨R,sub,label,?_⟩
    simp only [ite_eq_left act,ite_true,
      mark.mpr ⟨1,act⟩,countAt]
    omega
  obtain ⟨R,sub,label,pay⟩ := through_price w (by omega) B act
  refine ⟨R,sub,label,?_⟩
  simp only [ite_eq_right act,ite_true]
  omega


set_option maxHeartbeats 1200000 in
theorem slot (w : Witness F n c W) (hr : Right F c) (hn : 160 ≤ n) (hu : n ≤ 219)
    (hm : 16 ≤ W.card) (hh : W.card ≤ 27) (B : Finset ℕ) (hd : 0 < d) {flag : Bool}
    (mark : flag = true ↔ (StarEarly.active F c).Nonempty) :
    SmallBridgeExtend.Plus (throughRate flag) F n c B d
      (if d ∈ activeSet F c then SmallBridgeExtend.extra n W.card flag d else 0) := by
  have old := first_slot w hr hn hu hm hh B hd mark
  by_cases sm : d ≤ 6
  · have eq : d ∈ activeSet F c ↔ d ∈ StarEarly.active F c := by
      simp only [activeSet,StarEarly.active,mem_filter,mem_Icc,sm,
        show d ≤ 10 by omega]
    simpa only [SmallBridgeExtend.Plus,SmallBridgeFirst.Plus,eq,SmallBridgeExtend.extra,ite_eq_left sm] using old
  have no : d ∉ StarEarly.active F c := fun h => sm (mem_Icc.mp (mem_filter.mp h).1).2
  have ne : d ≠ 1 := by omega
  obtain ⟨R,sub,label,pay⟩ := old
  simp only [ite_eq_right no,ite_eq_right ne] at pay
  by_cases act : d ∈ activeSet F c
  case neg =>
    refine ⟨R,sub,label,?_⟩
    simp only [ite_eq_right act,ite_eq_right ne]
    exact pay
  obtain ⟨range,ha,hv⟩ := mem_filter.mp act
  have ten := (mem_Icc.mp range).2
  rw [ite_eq_left act,SmallBridgeExtend.extra,ite_eq_right sm,ite_eq_left ten]
  rcases le_total (115*StarEarly.fee n W.card d) (ADMixedTwo.cost ((n-1)/d)) with le|le
  · rw [min_eq_right le]
    refine ⟨R,sub,label,?_⟩
    simp only [ite_eq_left act,ite_eq_right ne]
    have le' := StarEarly.visit_fee w (by omega) hd
    omega
  rw [min_eq_left le]
  have width : (n-1)/d ≤ 69 := by
    have := (Nat.div_lt_iff_lt_mul hd).mpr (by omega : n-1 < 70*d)
    omega
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    PairWindow.aligned_window w.good w.inside w.point hd ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd ha window l r
  have hp := price.trans (ADMixedTwo.corrected_bound feasible (by omega) (StarWidths.room w.point d) width)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt,ite_eq_right ne,ite_eq_right ne]
  unfold PairWindow.contribution PairCells.rowsAt at hp
  omega

theorem oriented (w : Witness F n c W) (hr : Right F c)
    (hn : 160 ≤ n) (hu : n ≤ 219) (hm : 16 ≤ W.card) (hh : W.card ≤ 27) :
    Charge F n c (outlay n W.card) := by
  obtain ⟨B,ho,hq,reserve⟩ := reserve_outside w hn hu hm
  let flag := decide (StarEarly.active F c).Nonempty
  have mark : flag = true ↔ (StarEarly.active F c).Nonempty := by simp [flag]
  have cost := aggregateAt (throughRate flag) w (by omega) (SmallBridgeExtend.extra n W.card flag)
    ho hq reserve (fun _ hd => slot w hr hn hu hm hh B hd mark) (by
      intro i hi
      simp only [SmallBridgeExtend.extra,ite_eq_right (show ¬ i ≤ 6 by omega),ite_eq_right (show ¬ i ≤ 10 by omega)]
      exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega)))
  have close : ∑ d ∈ Icc 1 19, SmallBridgeExtend.extra n W.card flag d =
      ∑ d ∈ Icc 1 n, SmallBridgeExtend.extra n W.card flag d := by
    apply sum_subset
    · intro i hi
      have := mem_Icc.mp hi
      exact mem_Icc.mpr (by omega)
    intro i hi absent
    have low := (mem_Icc.mp hi).1
    have big : 19 < i := by
      by_contra! bad
      exact absent (mem_Icc.mpr ⟨low,bad⟩)
    have width : (n-1)/i < 15 :=
      (Nat.div_lt_iff_lt_mul (show 0 < i by omega)).mpr (by omega)
    simp only [SmallBridgeExtend.extra,ite_eq_right (show ¬ i ≤ 6 by omega),ite_eq_right (show ¬ i ≤ 10 by omega),StarEarly.fee,capacity,
      ite_eq_left (show (n-1)/i+1 < W.card by omega),Nat.zero_div,Nat.mul_zero]
  have total : amount n W.card flag ≤ outlay n W.card := by
    unfold outlay
    cases flag
    · exact le_max_left _ _
    exact le_max_right _ _
  rw [amount,ADFinal.total_eq,ADFinal.total_eq,close] at total
  exact cost.trans (Nat.add_le_add_right (Nat.add_le_add_left total _) _)

theorem estimate (w : Witness F n c W) (hn : 160 ≤ n) (hu : n ≤ 219)
    (hm : 16 ≤ W.card) (hh : W.card ≤ 27) : Charge F n c (outlay n W.card) := by
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w hr hn hu hm hh
  have cost := oriented (UnequalCentre.reverse_witness w) hr hn hu (by simpa using hm) (by simpa using hh)
  have rev (S : Block) : AP (reflected n S) ↔ AP S := by
    refine ⟨fun a => ?_,fun a => (a.line.reverse n).ap⟩
    simpa using (a.line.reverse n).ap
  have rr : regular (reflect n F) = reflect n (regular F) := by
    ext S
    simp only [mem_regular,mem_reflect,reflected_card,rev]
  have rc : crooked (through (reflect n F) (mirror n c)) =
      reflect n (crooked (through F c)) := by
    ext S
    simp only [mem_crooked,mem_through,mem_reflect,mem_reflected,rev]
  have one : ordinary (reflect n F) = reflect n (ordinary F) := by
    ext S
    simp only [ordinary,mem_byStep,mem_reflect,mem_regular,reflected_card,rev]
    constructor
    · rintro ⟨⟨a,b,t⟩,step⟩
      refine ⟨⟨a,b,t⟩,?_⟩
      have hs := (b.line.reverse n).step_eq (by rw [reflected_card]; omega)
      exact hs.trans step
    rintro ⟨⟨a,b,t⟩,step⟩
    have hs := (b.line.reverse n).step_eq (by rw [reflected_card]; omega)
    exact ⟨⟨a,b,t⟩,hs.symm.trans step⟩
  unfold Charge at cost
  rw [rc,rr,one,reflect_card,reflect_card,reflect_card,reflected_card] at cost
  exact cost


open Holes CoverGraph
open SmallBridgePlus (demand)

theorem demands (w : Witness F n c W) (r : Second F c x Y) (low : 4 ≤ Y.card)
    (hn : 160 ≤ n) (hu : n ≤ 219) (hm : 16 ≤ W.card) (hh : W.card ≤ 27)
    (bad : szabo n < F.card) :
    demand n W.card ≤ fees n W.card + 460*(gaps F c).card + 5*deficit n (ordinary F) := by
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have charge := estimate w hn hu hm hh
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have total := w.divide
  have num := base_decomp w.point
  rw [links_card w.point,card_board] at num
  obtain ⟨p,data⟩ := w.data
  have eq := data.atlas.eq
  unfold SmallBridgeFirst.Charge at charge
  unfold szabo at bad
  unfold demand fees SmallHeight.pairs
  rw [← Nat.choose_two_right]
  omega

end
end Conjectures.Erdos272.Middle.SmallBridgeEarly
