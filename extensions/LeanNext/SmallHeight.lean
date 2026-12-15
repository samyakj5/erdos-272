module

public import LeanNext.HighAvoid

/-!
An exact unweighted comparison for both witness sizes. At a tie, expose
the common part of two small members first, then their disjoint tails.
At distinct sizes, expose the first point and use two lists of length
at most k-1 on the remaining board. No intersection type is required.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint CoverGraph
open HighAvoid (layers first_hits)
open scoped Classical BigOperators
noncomputable section

variable {n k H j m : ℕ} {F : Family} {c u : ℤ} {B Y : Block}

/-- Integer rounding on each progression grid, including step one. -/
def gridSum (m k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => gridSum m k i + capacity k (m/(i+1))/4

def grid (n k : ℕ) := k.choose 3 + gridSum (n-1) k ((n-1)/(k-1))

theorem prefix_eq (m k j : ℕ) :
    gridSum m k j = ∑ d ∈ Icc 1 j, capacity k (m/d)/4 := by
  induction j with
  | zero => simp [gridSum]
  | succ j ih => rw [sum_Icc_succ_top (by omega),gridSum,ih]

theorem grids (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (lo : 2 ≤ Y.card) :
    (regular F).card ≤ grid n Y.card := by
  let G := (regular F).filter (fun S => Y.card ≤ S.card)
  have split : (regular F).card ≤ (smallProgressions F Y.card).card + G.card := by
    apply count_union
    intro S hs
    rcases lt_or_ge S.card Y.card with h | h
    · exact .inl (mem_filter.mpr ⟨hs,h⟩)
    exact .inr (mem_filter.mpr ⟨hs,h⟩)
  unfold grid
  rw [prefix_eq]
  refine split.trans (Nat.add_le_add (r.short_regular w le_rfl hk) ?_)
  have cover : G.card ≤
      ∑ d ∈ Icc 1 ((n-1)/(Y.card-1)), (longProgressions F Y.card d).card := by
    apply count_cover (longProgressions F Y.card)
    intro S hs
    obtain ⟨hs,size⟩ := mem_filter.mp hs
    have line := (mem_regular.mp hs).2.1.line
    have width := (line.bounds (w.inside (regular_sub _ hs))).2.2
    have top : step S ≤ (n-1)/(Y.card-1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < Y.card-1)).mpr
      rw [Nat.mul_comm]
      have := Nat.mul_le_mul_right (step S) (Nat.sub_le_sub_right size 1)
      omega
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,top⟩,
      mem_filter.mpr ⟨mem_byStep.mpr ⟨hs,rfl⟩,size⟩⟩
  refine cover.trans (sum_le_sum fun d hd => ?_)
  have := step_capacity w lo (show 0 < d from (mem_Icc.mp hd).1)
  omega

def twoLists (n k j : ℕ) :=
  layers k j n + layers (k-j) (k-j) (n-j)

/-- In the tie case the second small member can avoid any chosen
point of Y. The two price terms include every earlier exclusion. -/
theorem tie (w : Witness F n c B) (r : Second F c u Y) (eq : Y.card = B.card) :
    ∃ j, 1 ≤ j ∧ j < Y.card ∧ (crooked F).card ≤ twoLists n Y.card j := by
  have hy := (mem_avoids.mp r.misses).1
  obtain ⟨x,hx⟩ := w.good.ne w.many hy
  obtain ⟨T,ht,miss,size⟩ := w.others x
  let I := Y ∩ T
  have iy : I ⊆ Y := inter_subset_left
  have it : I ⊆ T := inter_subset_right
  obtain ⟨z,zy,zt⟩ := w.good.hits hy ht (w.good.ne w.many hy)
  have pos : 1 ≤ I.card := card_pos.mpr ⟨z,mem_inter.mpr ⟨zy,zt⟩⟩
  have small : I.card < Y.card := card_lt_card
    ((ssubset_iff_of_subset iy).mpr ⟨x,hx,fun h => miss (it h)⟩)
  let P := (crooked F).filter (fun S => ∃ y ∈ I, y ∈ S)
  let Q := (crooked F).filter (fun S => ¬ ∃ y ∈ I, y ∈ S)
  have ps : P ⊆ crooked F := filter_subset ..
  have qs : Q ⊆ crooked F := filter_subset ..
  have pf : P ⊆ F := fun _ h => (mem_crooked.mp (ps h)).1
  have qf : Q ⊆ F := fun _ h => (mem_crooked.mp (qs h)).1
  have ib := iy.trans (w.inside hy)
  have pc : P.card ≤ layers Y.card I.card (board n).card := by
    apply first_hits (w.good.sub pf) (fun _ h => (mem_crooked.mp (ps h)).2)
      (fun _ h => w.inside (pf h)) ib le_rfl (fun _ h => (mem_filter.mp h).2)
    intro y _
    obtain ⟨V,hv,no,vs⟩ := w.others y
    exact ⟨V,no,vs.trans_eq eq.symm,fun _ h => w.good.hits hv (pf h) (w.good.ne w.many hv)⟩
  have qb (S : Block) (hs : S ∈ Q) : S ⊆ board n \ I := by
    intro y h
    exact mem_sdiff.mpr ⟨w.inside (qf hs) h,fun hi => (mem_filter.mp hs).2 ⟨y,hi,h⟩⟩
  have hits (V : Block) (hv : V ∈ F) (S : Block) (hs : S ∈ Q) :
      ∃ y ∈ V \ I, y ∈ S := by
    obtain ⟨y,yv,ys⟩ := w.good.hits hv (qf hs) (w.good.ne w.many hv)
    exact ⟨y,mem_sdiff.mpr ⟨yv,(mem_sdiff.mp (qb _ hs ys)).2⟩,ys⟩
  have qc : Q.card ≤ layers (Y.card-I.card) (Y.card-I.card) (board n \ I).card := by
    apply first_hits (w.good.sub qf) (fun _ h => (mem_crooked.mp (qs h)).2) qb
      (sdiff_subset_sdiff (w.inside hy) Subset.rfl) (by rw [card_sdiff_of_subset iy])
      (hits Y hy)
    intro y h
    obtain ⟨yy,notI⟩ := mem_sdiff.mp h
    refine ⟨T \ I,fun h => notI (mem_inter.mpr ⟨yy,(mem_sdiff.mp h).1⟩),?_,hits T ht⟩
    rw [card_sdiff_of_subset it]
    omega
  rw [card_board] at pc
  rw [card_sdiff_of_subset ib,card_board] at qc
  have split : P.card + Q.card = (crooked F).card := card_filter_add_card_filter_not _
  exact ⟨I.card,pos,small,split.symm.le.trans (Nat.add_le_add pc qc)⟩

def strictPrice (n k H : ℕ) :=
  (n-1).choose 2 - (n-1-H).choose 2 + layers (k-1) (k-1) (n-1)

theorem strict (w : Witness F n c B) (r : Second F c u Y) (lt : Y.card < B.card)
    (hh : B.card ≤ H) : (crooked F).card ≤ strictPrice n Y.card H := by
  have off := HighAvoid.avoiders w r
  rw [HighAvoid.allowance,HighAvoid.width,ite_eq_left lt] at off
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have mono := Nat.choose_le_choose 2 (show n-1-H ≤ n-1-B.card by omega)
  have split : (crooked F).card ≤ (crooked (through F c)).card + (avoidRows F c).card := by
    apply count_union
    intro S hs
    by_cases hc : c ∈ S
    · obtain ⟨sf,bad⟩ := mem_crooked.mp hs
      exact .inl (mem_crooked.mpr ⟨mem_through.mpr ⟨sf,hc⟩,bad⟩)
    exact .inr (mem_avoids.mpr ⟨hs,hc⟩)
  unfold strictPrice
  omega

def fits (n k H : ℕ) : Prop :=
  (∀ j, 1 ≤ j → j < k → 1 + grid n k + twoLists n k j ≤ szabo n) ∧
  (k < H → 1 + grid n k + strictPrice n k H ≤ szabo n)

theorem of_fits (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card ≤ B.card)
    (lo : 3 ≤ Y.card) (hh : B.card ≤ H) (ok : fits n Y.card H) :
    F.card ≤ szabo n := by
  have small := (TwoPairs.three_le_second_iff w r).mp lo
  have reg := grids w r hk (by omega)
  have split := split_regular F
  rcases eq_or_lt_of_le hk with eq | lt
  · obtain ⟨j,hj,smallj,cap⟩ := tie w r eq
    have := ok.1 j hj smallj
    omega
  have pass := ok.2 (lt.trans_le hh)
  have cap := strict w r lt hh
  omega

end
end Conjectures.Erdos272.Middle.SmallHeight
