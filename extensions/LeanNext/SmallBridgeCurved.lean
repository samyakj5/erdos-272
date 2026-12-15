module

public import LeanNext.SmallBridgeSlope

/-! A near-unit root price when the ordinary grid is large. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeTail
open Finset WorstPoint Holes CoverGraph CloseRows ShortBound
open scoped Classical BigOperators
noncomputable section

variable {n q : ℕ} {F G A : Family} {B Y : Block} {c u a : ℤ}

theorem root_clip (data : Data n 6 A G a) (c : ℤ)
    (ok : ready n q = true) (many : 2*q*(n+1-2*q) < A.card) :
    4*G.card ≤ 2*PairRay.Hit.totalHit {c} G 2 + 4*q+deficit n A := by
  let P := PairRay.Hit.touching {c} G
  have sub : P ⊆ G := filter_subset ..
  have ext : P ∪ A ⊆ G ∪ A := union_subset_union sub Subset.rfl
  have h : Data n 6 A P a := ⟨data.atlas,data.inside.sub ext,data.good.sub ext,
    fun _ hs => data.crooked (sub hs),fun _ hs => data.big (sub hs)⟩
  have all (S : Block) (hs : S ∈ P) : c ∈ core S := by
    obtain ⟨x,hx,hc⟩ := (mem_filter.mp hs).2
    rwa [mem_singleton.mp hx] at hc
  have empty : near P 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun S hs => by
    obtain ⟨hs,sz⟩ := mem_filter.mp hs
    exact (h.fringe (by decide) hs).not_ge sz
  have eq : PairRay.Hit.totalHit {c} G 2 + (near P 1).card = 2*G.card := by
    have split := PairRay.Hit.split data (by decide : 3*2 ≤ 6+1) {c}
    change PairRay.Hit.totalHit {c} G 2 + (∑ i ∈ range 2, (near P i).card) = _ at split
    simpa only [sum_range_succ,sum_range_zero,empty,card_empty,zero_add] using split
  linarith only [eq,slope h all ok many]

theorem root_bound (w : Witness F n c B) (r : Second F c u Y)
    (six : Y.card = 6) (hi : n ≤ 368)
    (ok : ready n q = true) (many : 2*q*(n+1-2*q) < (ordinary F).card) :
    4*(crooked (through F c)).card ≤ SmallHeight.rootPrice n B.card +
      4*q + deficit n (ordinary F) := by
  let R := crooked (through F c)
  let G := R.filter (fun S => 6 ≤ S.card)
  let L := R.filter (fun S => ¬ 6 ≤ S.card)
  have split : G.card + L.card = R.card := card_filter_add_card_filter_not _
  have sub : R ⊆ F := (filter_subset ..).trans (through_sub ..)
  have short : L.card ≤ n-2 := by
    by_cases live : L.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp live,card_empty]; exact Nat.zero_le _
    have ls : L ⊆ R := filter_subset ..
    have lf := ls.trans sub
    have both (S : Block) (hs : S ∈ L) : c ∈ S ∧ u ∈ S :=
      WitnessSplit.short_points w r (lf hs) (by have := (mem_filter.mp hs).2; omega)
    have := PairRay.fixed_pair (w.good.sub lf) (w.inside.sub lf)
      (fun {_} hs => (both _ hs).1) (fun {_} hs => (both _ hs).2) r.diff
      (fun _ hs => (mem_crooked.mp (ls hs)).2) live
    omega
  have gr : G ⊆ R := filter_subset ..
  have gf := gr.trans sub
  have cf : Star G c := fun {_} hs => (mem_through.mp (mem_crooked.mp (gr hs)).1).2
  have hw := (mem_avoids.mp w.misses).1
  have size := (card_le_card (w.inside hw)).trans_eq (card_board n)
  have hd := PairRay.Channel.rates hi (by decide : 2 ≤ 2) (by decide)
  have price := PairRay.Ridge.hit hd (w.good.sub gf) (w.inside.sub gf)
    (W := board n) (D := {c}) (fun _ hs => w.inside (gf hs)) Subset.rfl
    cf (mem_singleton_self c) w.point (mem_avoids.mp w.misses).2
    (fun _ hs => w.good.hits hw (gf hs) (w.good.ne w.many hw)) le_rfl
    (show B.card ≤ (board n).card by rw [card_board]; exact size)
  rw [card_board] at price
  change 2*PairRay.Hit.totalHit {c} G 2 + B.card^2 ≤ B.card*(2*n+7)+48 at price
  obtain ⟨p,hp⟩ := w.data
  have os : ordinary F ⊆ F := step_sub (A := regular F) Subset.rfl 1
  have fg := union_subset gf os
  have data : Data n 6 (ordinary F) G p := ⟨hp.atlas,w.inside.sub fg,w.good.sub fg,
    fun _ hs => (mem_crooked.mp (gr hs)).2,fun _ hs => (mem_filter.mp hs).2⟩
  have cost := root_clip data c ok many
  change 4*R.card ≤ _
  unfold SmallHeight.rootPrice
  omega

end
end Conjectures.Erdos272.Middle.SmallBridgeTail
