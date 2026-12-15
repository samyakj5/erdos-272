module

public import LeanNext.ADLowerWindow
public import LeanNext.TripleAntichain
public import LeanNext.UnequalEnd

/-!
Height four in the second-minimum-three case. Use four contacts for
members containing the centre and at most four more for those missing
it. Each contact inside the central block costs at most three times
the exterior size. The ordinary interval price absorbs this cost for
two contacts and gives an additional deduction when only one is present.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerFour
open Finset WorstPoint CoverGraph
open ADLowerWindow (band lost)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {W Y S : Block} {n : ℕ} {c u : ℤ} {e : Pair} {P : Pool}

private def hit (P : Pool) (S : Block) : Prop :=
  ∃ e ∈ P, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2

private theorem avoid_contacts (w : Witness F n c W)
    (g : Graph ((board n).erase c) (adj F n c)) :
    ∃ Q : Pool, Q.card ≤ 4 ∧ ∀ S ∈ avoids F c, hit Q S := by
  rcases g.classify with sep|tri
  · obtain ⟨a,b,d,f,ab,df,ad,af,bd,bf⟩ := sep
    refine ⟨({a,b} : Block) ×ˢ ({d,f} : Block),?_,?_⟩
    · simp [card_product,g.ne ab,g.ne df]
    intro S hs
    have cv := avoider_cover w hs
    rcases cv ab with ha|hb <;> rcases cv df with hd|hf
    · exact ⟨(a,d),by simp,ha,hd,ad⟩
    · exact ⟨(a,f),by simp,ha,hf,af⟩
    · exact ⟨(b,d),by simp,hb,hd,bd⟩
    exact ⟨(b,f),by simp,hb,hf,bf⟩
  obtain ⟨a,b,d,ab,ad,bd,_⟩ := tri
  refine ⟨{(a,b),(a,d),(b,d)},?_,?_⟩
  · have h1 := card_insert_le (a,b) ({(a,d),(b,d)} : Pool)
    have h2 := card_insert_le (a,d) ({(b,d)} : Pool)
    rw [card_singleton] at h2
    omega
  intro S hs
  have cv := avoider_cover w hs
  rcases cv ab with ha|hb
  · rcases cv bd with hb|hd
    · exact ⟨(a,b),by simp,ha,hb,g.ne ab⟩
    exact ⟨(a,d),by simp,ha,hd,g.ne ad⟩
  rcases cv ad with ha|hd
  · exact ⟨(a,b),by simp,ha,hb,g.ne ab⟩
  exact ⟨(b,d),by simp,hb,hd,g.ne bd⟩

private theorem contacts (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : W.card = 4) :
    ∃ P : Pool, P.card ≤ 8 ∧ ∀ S ∈ F, hit P S := by
  obtain ⟨Q,bound,hQ⟩ := avoid_contacts w (graph w r hk (by omega))
  let A := W.image (fun x => (c,x))
  refine ⟨A ∪ Q,?_,?_⟩
  · have size : A.card ≤ W.card := card_image_le
    have := card_union_le A Q
    omega
  intro S hs
  by_cases hc : c ∈ S
  · obtain ⟨hw,miss⟩ := mem_avoids.mp w.misses
    obtain ⟨x,hx,hxs⟩ := w.good.hits hw hs (w.good.ne w.many hw)
    exact ⟨(c,x),mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩),hc,hxs,fun eq => miss ((show c = x from eq) ▸ hx)⟩
  obtain ⟨e,he,he'⟩ := hQ S (mem_avoids.mpr ⟨hs,hc⟩)
  exact ⟨e,mem_union_right _ he,he'⟩

private def marked (n : ℕ) (e : Pair) : Prop :=
  e.1 ∈ ADLowerWindow.core n ∧ e.2 ∈ ADLowerWindow.core n ∧ e.1 ≠ e.2

private def group (F : Family) (e : Pair) : Family :=
  (crooked F).filter (fun S => e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2)

private def gain (F : Family) (n : ℕ) := n-2-3*lost F n

private theorem group_cost (w : Witness F n c W) (e : Pair) :
    (group F e).card + (if marked n e then gain F n else 0) ≤ n-2 := by
  by_cases ne : (group F e).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    unfold gain
    split <;> omega
  have sub : group F e ⊆ crooked F := filter_subset ..
  have left : Star (group F e) e.1 := fun _ hs => (mem_filter.mp hs).2.1
  have right : Star (group F e) e.2 := fun _ hs => (mem_filter.mp hs).2.2.1
  have diff : e.1 ≠ e.2 := by
    obtain ⟨S,hs⟩ := ne
    exact (mem_filter.mp hs).2.2.2
  have incl : group F e ⊆ F := fun _ hs => (mem_crooked.mp (sub hs)).1
  have data : PriceLink.ClassData (group F e) e.1 e.2 0 :=
    ⟨w.good.sub incl,left,right,diff,fun _ hs => (mem_crooked.mp (sub hs)).2,
      fun _ _ => Nat.zero_le _⟩
  have ok : PriceLink.occupied (group F e) ⊆ board n := by
    intro z hz
    obtain ⟨S,hs,hz⟩ := mem_biUnion.mp hz
    exact w.inside (incl hs) hz
  have bound := card_le_card ok
  rw [card_board] at bound
  have full := data.fixed ne
  split
  next hm =>
    have dist : (e.2-e.1).natAbs ≤ 50 := by
      have x := mem_Icc.mp hm.1
      have y := mem_Icc.mp hm.2.1
      unfold ADLowerWindow.radius at x y
      omega
    have inside : band F n ⊆ F := (filter_subset ..).trans (step_sub Subset.rfl 1)
    have through (Q : Block) (hQ : Q ∈ band F n) : Line Q 1 ∧ e.1 ∈ Q ∧ e.2 ∈ Q := by
      obtain ⟨ho,all⟩ := mem_filter.mp hQ
      exact ⟨byStep_line (F := F) Subset.rfl ho,all hm.1,all hm.2.1⟩
    have small : (group F e).card ≤ 3*lost F n :=
      TripleAntichain.bound_three w.good w.inside sub left right diff dist inside through
    unfold gain
    omega
  omega

private theorem account (w : Witness F n c W) (size : P.card ≤ 8)
    (all : ∀ S ∈ F, hit P S) :
    (crooked F).card + (P.filter (marked n)).card * gain F n ≤ 8*(n-2) := by
  have cover : (crooked F).card ≤ ∑ e ∈ P, (group F e).card := by
    apply count_cover (group F)
    intro S hs
    obtain ⟨e,he,p⟩ := all S (mem_crooked.mp hs).1
    exact ⟨e,he,mem_filter.mpr ⟨hs,p⟩⟩
  have pay := sum_le_sum (s := P) (fun e _ => group_cost w e)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at pay
  exact (Nat.add_le_add_right cover _).trans (pay.trans (Nat.mul_le_mul_right _ size))

private theorem combined (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 91) (hm : W.card = 4) :
    (ordinary F).card + (crooked F).card + 25 ≤
      TripleEnd.stepCost (n-1) 1 + 3 + 7*(n-2) := by
  obtain ⟨P,size,hp⟩ := contacts w r hk hm
  let K := P.filter (marked n)
  have central (S : Block) (hs : S ∈ ordinary F) (sub : S ⊆ ADLowerWindow.core n) : hit K S := by
    obtain ⟨e,he,x,y,ne⟩ := hp S (step_sub Subset.rfl 1 hs)
    exact ⟨e,mem_filter.mpr ⟨he,sub x,sub y,ne⟩,x,y,ne⟩
  have bill : (crooked F).card + K.card * gain F n ≤ 8*(n-2) :=
    account w size hp
  by_cases empty : K.card = 0
  · have no (S : Block) (hs : S ∈ ordinary F) : ¬ S ⊆ ADLowerWindow.core n := by
      intro sub
      obtain ⟨e,he,_⟩ := central S hs sub
      exact (card_pos.mpr ⟨e,he⟩).ne' empty
    have := ADLowerWindow.none w hn hu no
    omega
  by_cases single : K.card = 1
  · obtain ⟨e,he⟩ := card_eq_one.mp single
    have edge : e ∈ K := by rw [he]; exact mem_singleton_self e
    have ne : e.1 ≠ e.2 := (mem_filter.mp edge).2.2.2
    have forced (S : Block) (hs : S ∈ ordinary F) (sub : S ⊆ ADLowerWindow.core n) :
        e.1 ∈ S ∧ e.2 ∈ S := by
      obtain ⟨p,hp,x,y,_⟩ := central S hs sub
      rw [he,mem_singleton] at hp
      subst p
      exact ⟨x,y⟩
    have holes := ADLowerWindow.one w hn hu ne forced
    rw [single,one_mul,gain] at bill
    omega
  have rep := Nat.mul_le_mul_right (gain F n) (show 2 ≤ K.card by omega)
  have bound := (Nat.add_le_add_left rep (crooked F).card).trans bill
  unfold gain at bound
  have holes := ADLowerWindow.many w hn hu
  omega

private theorem regular_price (w : Witness F n c W) (hn : 80 ≤ n) (hm : W.card = 4) :
    (regular F).card + UnequalEnd.costStep (n-1) 1 ≤
      (ordinary F).card + UnequalEnd.cost n + 12 := by
  let D := Icc 1 ((n-1)/3)
  have one : 1 ∈ D := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have cover : (regular F).card ≤ (smallProgressions F 4).card +
      ∑ d ∈ D, (longProgressions F 4 d).card := by
    let G := (regular F).filter (fun S => 4 ≤ S.card)
    have split : (regular F).card ≤ (smallProgressions F 4).card + G.card := by
      apply count_union
      intro S hs
      rcases lt_or_ge S.card 4 with h|h
      · exact .inl (mem_filter.mpr ⟨hs,h⟩)
      exact .inr (mem_filter.mpr ⟨hs,h⟩)
    refine split.trans (Nat.add_le_add_left ?_ _)
    apply count_cover (longProgressions F 4)
    intro S hs
    obtain ⟨hr,s⟩ := mem_filter.mp hs
    have line := (mem_regular.mp hr).2.1.line
    have width := (line.bounds (w.inside (regular_sub _ hr))).2.2
    have top : step S ≤ (n-1)/3 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
      rw [Nat.mul_comm]
      have := Nat.mul_le_mul_right (step S) (show 3 ≤ S.card-1 by omega)
      omega
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,top⟩,mem_filter.mpr ⟨mem_byStep.mpr ⟨hr,rfl⟩,s⟩⟩
  have cost : (∑ d ∈ D.erase 1, (longProgressions F 4 d).card) ≤
      ∑ d ∈ D.erase 1, UnequalEnd.costStep (n-1) d := by
    apply sum_le_sum
    intro d hd
    have h := step_capacity w (show 2 ≤ 4 by decide)
      (show 0 < d from (mem_Icc.mp (mem_erase.mp hd).2).1)
    unfold UnequalEnd.costStep
    omega
  have first : (longProgressions F 4 1).card ≤ (ordinary F).card :=
    card_le_card (filter_subset ..)
  have short := UnequalEnd.regular_triples w (by omega)
  rw [← sum_erase_add D _ one] at cover
  rw [UnequalEnd.cost,UnequalEnd.prefix_eq,
    ← sum_erase_add D (UnequalEnd.costStep (n-1)) one]
  omega

private def test (n : ℕ) : Bool :=
  decide (TripleEnd.stepCost (n-1) 1 + 3 = UnequalEnd.costStep (n-1) 1 + 6 ∧
    2*(UnequalEnd.cost n + 7*n-20) + n ≤ n*n + 2*(1+(n-1)/4))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem passed : ∀ i ∈ range 12, test (80+i) = true := by decide +kernel

theorem four (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 91) (hm : W.card = 4) :
    F.card ≤ szabo n := by
  have pay := passed (n-80) (mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hn,test,decide_eq_true_eq] at pay
  have both := combined w r hk hn hu hm
  have long := regular_price w hn hm
  have tiny := (TwoPairs.three_le_second_iff w r).mp hk.ge
  have split := split_regular F
  have count := pairs_card (board n)
  rw [card_pairs,card_board] at count
  unfold szabo base
  omega

end
end Conjectures.Erdos272.Middle.ADLowerFour
