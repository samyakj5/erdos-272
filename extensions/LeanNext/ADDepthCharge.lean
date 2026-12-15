module

public import LeanNext.ADDepth

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two and
eq:pairs-budget. Use the exact mask through any chosen cutoff.
Preserve the fact that every blocker was selected from a nonaligned
step at or below that cutoff. No selected step pays a reserve fee. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADDepthCharge
open Finset WorstPoint ReserveGrid PairAggregate StarNegative CoverGraph UnequalHigh
open ADDepth (Valid flagged rate)
open ADFront (Slot mixed mem_mixed)
open ADSeries (outside outside_obstruction fits)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n d g k M z : ℕ} {c u : ℤ} {C : ℕ → ℕ}

theorem scaled (w : Witness F n c W) {pay : ℕ → ℕ}
    (cap : ∀ d ∈ outside F c g, countAt F c d ≤ pay d) (test : fits n g z pay) :
    ∃ B : Finset ℕ, B ⊆ outside F c g ∧ Witnessed F c B ∧ quota n c B = 0 ∧
      115*(∑ i ∈ outside F c g, countAt F c i) ≤ 100*(blockPool n c B).card + 5*z := by
  let A := outside F c g
  have witnessed (B : Finset ℕ) (hs : B ⊆ A) : Witnessed F c B :=
    fun _ h => (outside_obstruction (hs h)).2.2
  by_cases he : A.Nonempty
  case neg =>
    refine ⟨∅,empty_subset _, witnessed _ (empty_subset _), no_quota (d := 2) (empty_subset _) n c, ?_⟩
    have empty : outside F c g = ∅ := not_nonempty_iff_eq_empty.mp he
    rw [empty, sum_empty, mul_zero]
    exact Nat.zero_le _
  obtain ⟨i,hi,least⟩ := exists_min_image A id he
  obtain ⟨two,six,_⟩ := outside_obstruction hi
  obtain ⟨single,both⟩ := test i (mem_Icc.mpr ⟨two,six⟩)
  have pos : 0 < i := by omega
  have first := cap i hi
  by_cases more : (A.erase i).Nonempty
  case neg =>
    have one : ({i} : Finset ℕ) ⊆ {i,i+1} := singleton_subset_iff.mpr (by simp)
    refine ⟨{i},singleton_subset_iff.mpr hi,witnessed _ (singleton_subset_iff.mpr hi),no_quota one n c,?_⟩
    have eq : (∑ d ∈ A, countAt F c d) = countAt F c i := by
      rw [← add_sum_erase _ _ hi,not_nonempty_iff_eq_empty.mp more,sum_empty,Nat.add_zero]
    rw [eq]
    have near := lower_zone w.point pos
    have pool1 : (pairs (zone n c i)).card ≤ (blockPool n c {i}).card :=
      card_le_card (zone_pool (by simp))
    omega
  obtain ⟨j,hj,nextLeast⟩ := exists_min_image (A.erase i) id more
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  have lt : i < j := lt_of_le_of_ne (least j mem) ne.symm
  have six' := (outside_obstruction mem).2.1
  have sub : ({i,j} : Finset ℕ) ⊆ A := insert_subset hi (singleton_subset_iff.mpr mem)
  refine ⟨{i,j},sub,witnessed _ sub,ADOuter.free n c i j,?_⟩
  change 115*(∑ d ∈ A, countAt F c d) ≤ 100*(blockPool n c {i,j}).card + 5*z
  have tail : A.erase i ⊆ Icc j g := fun d hd =>
    mem_Icc.mpr ⟨nextLeast d hd,
      (outside_obstruction (mem_erase.mp hd).2).2.1⟩
  have cost : (∑ d ∈ A.erase i, countAt F c d) ≤ ∑ d ∈ Icc j g, pay d := by
    refine le_trans ?_ (sum_le_sum_of_subset tail)
    exact sum_le_sum (fun d hd => cap d (mem_erase.mp hd).2)
  have full := Nat.add_le_add first cost
  rw [add_sum_erase _ _ hi] at full
  have bill := both j (mem_Icc.mpr ⟨lt,six'⟩)
  have := ADOuter.pool w.point pos (show 0 < j by omega)
  omega


def Can (F : Family) (n : ℕ) (c : ℤ) (g : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ B, B ⊆ outside F c g → Witnessed F c B → ∀ d, d ∈ mixed F c g →
    Slot (fun _ => 0) F n c B g d (C d)

def pay (n h k d : ℕ) := if flagged k d then 0 else StarEarly.fee n h d

def extra (C : ℕ → ℕ) (g k n h d : ℕ) :=
  let raw := 115*StarEarly.fee n h d
  if d ≤ g then
    if k = 0 ∨ (d ≠ 1 ∧ ¬ flagged k d) then 0 else
    min (C d-rate g k d ((n-1)/d)) raw
  else raw

theorem slot (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (hm : 3 ≤ W.card) (v : Valid F c g k) (can : Can F n c g C)
    {B : Finset ℕ} (sub : B ⊆ outside F c g) (ho : Witnessed F c B) (hd : 0 < d) :
    Slot (rate g k d) F n c B g d
      (if d ∈ mixed F c g then extra C g k n W.card d else 0) := by
  by_cases act : d ∈ mixed F c g
  case neg => exact ADDepth.through_price w hr hu v B hd (fun h => (act h).elim)
  have top := (mem_mixed.mp act).2.1
  have pos := v.1.mpr ⟨d,act⟩
  have used : ¬ (k = 0 ∨ (d ≠ 1 ∧ ¬ flagged k d)) := by
    rintro (zero|⟨ne,off⟩)
    · omega
    exact off ((v.2 d (by omega) top).mpr act)
  simp only [ite_eq_left act,extra,ite_eq_left top,ite_eq_right used]
  rcases le_total (C d-rate g k d ((n-1)/d)) (115*StarEarly.fee n W.card d) with a|a
  · rw [min_eq_left a]
    obtain ⟨R,inc,label,hp⟩ := can B sub ho d act
    dsimp only at hp
    exact ⟨R,inc,label,by omega⟩
  rw [min_eq_right a]
  exact ADDepth.through_price w hr hu v B hd
    (fun _ => Nat.mul_le_mul_left _ (StarEarly.visit_fee w hm hd))

def base (g k n : ℕ) := ADFinal.total (fun d => rate g k d ((n-1)/d)) n

def expense (C : ℕ → ℕ) (g k n h : ℕ) :=
  base g k n + ADFinal.total (extra C g k n h) n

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
  obtain ⟨B,sub,ho,hq,reserve⟩ := scaled w cap ok
  rw [expense,base,ADFinal.total_eq,ADFinal.total_eq]
  refine ADFront.aggregateIndexed (rate g k) w room (extra C g k n W.card) ho hq reserve
    (fun _ hd => slot w hr hu hm v can sub ho hd) ?_
  intro i hi
  simp only [extra,ite_eq_right (show ¬ i ≤ g by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w hm (by omega))

/-- Work backwards from the three strict graph inequalities to find
the largest candidate reserve. Both the reserve and the three tests
are still checked, so this function only chooses the candidate. -/
def limit (n h M : ℕ) :=
  let twice := 2*pairCount (n-1-h)
  let l := pairCount (n-1)
  let top := 230*(n+(n-1)/4)
  let amount := fun b j => (top + 15*j - 1)/2 - 115*b
  min (amount (2*M) twice)
    (min (amount (3*M-2) (max twice (l-edgeLimit n-exceptional n)))
      (amount (4*M-4) (max twice (l-h-exceptional n))))

def testAt (n h g k M e : ℕ) : Bool :=
  let z := (limit n h M-e)/5
  ADSharpHigh.test n h (e+5*z) M && decide (fits n g z (pay n h k))

def test (C : ℕ → ℕ) (g k n h M : ℕ) := testAt n h g k M (expense C g k n h)

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 92 ≤ n) (hu : n ≤ 299) (hm : 4 ≤ W.card)
    (room : g ≤ n) (v : Valid F c g k) (can : Can F n c g C)
    (p : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
    (ok : test C g k n W.card M = true) : F.card ≤ szabo n := by
  simp only [test,testAt,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ADFront.priced_bound w r hk hn hu hm
    (charge w hr hu (by omega) room v can ok.2) p enough (ADSharpHigh.test_ok ok.1)

end
end Conjectures.Erdos272.Middle.ADDepthCharge
