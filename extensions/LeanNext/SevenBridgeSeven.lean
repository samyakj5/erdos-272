module

public import LeanNext.SevenBridgeApply
public import LeanNext.SevenBridgeHits

/-!
Proposition lg:seven on 294 through 299 with second minimum seven
and first minimum at most fifteen. One scalar comparison covers each
of three alternatives. No spatial subdivision is needed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset WorstPoint Holes
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {F : Family} {B Y : Block} {c u : ℤ}

private theorem short_count (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 7) :
    ((crooked F).filter fun S => S.card < 7).card ≤ n-2 := by
  let L := (crooked F).filter fun S => S.card < 7
  change L.card ≤ n-2
  by_cases live : L.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp live,card_empty]; exact Nat.zero_le _
  have lf : L ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have both (S : Block) (hs : S ∈ L) : c ∈ S ∧ u ∈ S :=
    WitnessSplit.short_points w r (lf hs) (by have := (mem_filter.mp hs).2; omega)
  have := PairRay.fixed_pair (w.good.sub lf) (w.inside.sub lf)
    (fun {_} hs => (both _ hs).1) (fun {_} hs => (both _ hs).2) r.diff
    (fun _ hs => (mem_crooked.mp (mem_filter.mp hs).1).2) live
  omega

private theorem regular_tall (w : Witness F n c B) (tall : ∀ S ∈ F, 7 ≤ S.card) :
    4*(regular F).card + deficit n (ordinary F) ≤ WorstPoint.Gram.base n 7 := by
  obtain ⟨a,h⟩ := w.data
  have eq := h.atlas.eq
  have split := regular_split w (by decide : 2 ≤ 7)
  have empty : smallProgressions F 7 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨hs,lt⟩ := mem_filter.mp hs
    exact lt.not_ge (tall S (regular_sub _ hs))
  rw [empty,card_empty] at split
  have caps := sum_le_sum (s:=Icc 2 ((n-1)/(7-1))) (fun d hd =>
    step_capacity w (by decide : 2 ≤ 7) (show 0 < d by have := (mem_Icc.mp hd).1; omega))
  rw [← mul_sum,← cap_eq] at caps
  unfold WorstPoint.Gram.base
  omega

private theorem sparse_case (w : Witness F n c B) (r : Second F c u Y)
    (order : Y.card ≤ B.card) (hk : Y.card = 7) (lo : 294 ≤ n) (hi : n ≤ 299)
    (sparse : WorstPoint.Gram.Sparse F n Y.card)
    (pass : gate n B.card 8 (WorstPoint.Gram.base n 8+4*n) (36+B.card) 6 0 = true) :
    F.card ≤ szabo n := by
  have sub : mainRows F 8 ⊆ crooked F := filter_subset ..
  have empty : ((mainRows F 8).filter fun S => S.card < 8) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨hs,lt⟩ := mem_filter.mp hs
    exact lt.not_ge (mem_filter.mp hs).2
  have price := apply_gate w sub (by decide : 6 ≤ 8) (by omega) (by omega) hi
    (by rw [empty,card_empty])
    (fun hd => twin w r hk order lo (sub.trans (filter_subset ..)) hd) pass
  rw [hk] at sparse
  have rows := sparse.split_count w (by decide : 4 ≤ 7) le_rfl
  rw [show (7:ℕ)+1 = 8 by decide] at rows
  have caps := sum_le_sum (s:=Icc 2 ((n-1)/7)) (fun d hd =>
    step_capacity w (by decide : 2 ≤ 8) (show 0 < d by have := (mem_Icc.mp hd).1; omega))
  rw [← mul_sum,← cap_eq] at caps
  obtain ⟨a,data⟩ := w.data
  have eq := data.atlas.eq
  unfold WorstPoint.Gram.base at price
  rw [show (8:ℕ)-1 = 7 by decide] at price
  omega

theorem seven (w : Witness F n c B) (r : Second F c u Y)
    (order : Y.card ≤ B.card) (hk : Y.card = 7) (height : B.card ≤ 15)
    (lo : 294 ≤ n) (hi : n ≤ 299) : F.card ≤ szabo n := by
  obtain ⟨⟨sp,full⟩,small⟩ := table lo hi (by omega : 7 ≤ B.card) height
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have split := split_regular F
  have sub : crooked F ⊆ F := filter_subset ..
  by_cases tall : ∀ S ∈ F, 7 ≤ S.card
  · rcases WorstPoint.Gram.split w r (by omega) (by omega) with ⟨I,X,T,z⟩ | sparse
    · have empty : ((crooked F).filter fun S => S.card < 7) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro S hs
        obtain ⟨hs,lt⟩ := mem_filter.mp hs
        exact lt.not_ge (tall S (sub hs))
      have paid := apply_gate w (show crooked F ⊆ crooked F from Subset.rfl)
        (by decide : 6 ≤ 7) (by omega) (by omega) hi
        (by rw [empty,card_empty])
        (fun hd => hit w r hk order lo z (.inl ⟨rfl,rfl⟩) sub hd) full
      have cap := regular_tall w tall
      omega
    exact sparse_case w r order hk lo hi sparse sp
  push Not at tall
  obtain ⟨S,hs,short⟩ := tall
  obtain ⟨I,X,T,z,eq⟩ := shortened w r lo hk hs short
  have paid := apply_gate w (show crooked F ⊆ crooked F from Subset.rfl)
    (by decide : 6 ≤ 7) (by omega) (by omega) hi
    (short_count w r hk) (fun hd => hit w r hk order lo z (.inr ⟨rfl,rfl,eq⟩) sub hd) small
  have cap := r.regular_cap w (by decide : 2 ≤ 7) (by omega) order
  omega

end
end Conjectures.Erdos272.Middle.SevenBridge
