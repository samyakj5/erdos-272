module

public import LeanNext.SmallHeightWeight

/-! At second minimum six, clip also the rooted rows of size at least
six. Every charged core in the first layer now contains the same point
and so there are at most two such cores per eligible label and step. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint Holes CoverGraph CloseRows ShortBound
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {F G A : Family} {B Y : Block} {c u a : ℤ}

theorem root_near (data : Data n 6 A G a) (base : Hit.Base G 1) :
    (near G 1).card ≤ deficit n A + 2*(n/4)*(exterior n A).card := by
  have cover := data.range_cover (by decide : 3*1+2 ≤ 6)
  have per (j : ℕ) (_ : j ∈ range (n/4)) :
      (atStep G 1 (j+1)).card ≤ 2*(Holes.allowed n A (1*(j+1))).card := by
    have s : atStep G 1 (j+1) ⊆ G := (filter_subset ..).trans (filter_subset ..)
    have h := data.make (by decide : 3*1+2 ≤ 6) (Nat.succ_pos j)
    rw [mul_comm]
    refine le_trans ?_ (touch_card (Hit.witness_fan h (base.sub s)) _)
    apply card_le_card
    intro S hs
    obtain ⟨z,hz⟩ := card_pos.mp (h.positive hs)
    exact mem_filter.mpr ⟨hs,z,h.labels hs hz,hz⟩
  have total := cover.trans (sum_le_sum per)
  rw [← mul_sum] at total
  exact total.trans (Slope.levels data.atlas 1 (n/4))

theorem root_clip (data : Data n 6 A G a) (c : ℤ) :
    2*G.card ≤ PairRay.Hit.totalHit {c} G 2 +
      (deficit n A + 2*(n/4)*(exterior n A).card) := by
  let P := PairRay.Hit.touching {c} G
  have sub : P ⊆ G := filter_subset ..
  have ext : P ∪ A ⊆ G ∪ A := union_subset_union sub Subset.rfl
  have h : Data n 6 A P a := ⟨data.atlas,data.inside.sub ext,data.good.sub ext,
    fun _ hs => data.crooked (sub hs),fun _ hs => data.big (sub hs)⟩
  have base : Hit.Base P 1 := ⟨{c},(card_singleton _).le,fun _ hs => (mem_filter.mp hs).2⟩
  have empty : near P 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun S hs => by
    obtain ⟨hs,sz⟩ := mem_filter.mp hs
    exact (h.fringe (by decide) hs).not_ge sz
  have eq : PairRay.Hit.totalHit {c} G 2 + (near P 1).card = 2*G.card := by
    have split := PairRay.Hit.split data (by decide : 3*2 ≤ 6+1) {c}
    change PairRay.Hit.totalHit {c} G 2 + (∑ i ∈ range 2, (near P i).card) = _ at split
    simpa only [sum_range_succ,sum_range_zero,empty,card_empty,zero_add] using split
  rw [← eq]
  exact Nat.add_le_add_left (root_near h base) _

def rootPrice (n h : ℕ) := h*(2*n+7)+48-h^2 + 4*(n-2)

theorem root_bound (w : Witness F n c B) (r : Second F c u Y)
    (six : Y.card = 6) (hi : n ≤ 368) :
    4*(crooked (through F c)).card ≤ rootPrice n B.card +
      2*deficit n (ordinary F) + 4*(n/4)*(exterior n (ordinary F)).card := by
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
  have cost := root_clip data c
  change 4*R.card ≤ _
  unfold rootPrice
  rw [show 4*(n/4)*(exterior n (ordinary F)).card =
      2*(2*(n/4)*(exterior n (ordinary F)).card) by ring]
  omega

theorem root_simple (w : Witness F n c B) (r : Second F c u Y)
    (six : Y.card = 6) (hi : n ≤ 368) :
    4*(crooked (through F c)).card ≤ rootPrice n B.card + 3*deficit n (ordinary F) := by
  have bound := root_bound w r six hi
  obtain ⟨p,hp⟩ := w.data
  have area := hp.atlas.space
  have cut := hp.atlas.cut
  have price := Nat.mul_le_mul_right (exterior n (ordinary F)).card
    (show 4*(n/4) ≤ 2*n-(exterior n (ordinary F)).card by omega)
  rw [mul_comm (2*n-(exterior n (ordinary F)).card)] at price
  omega

end
end Conjectures.Erdos272.Middle.SmallHeight
