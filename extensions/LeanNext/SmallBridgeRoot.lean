module

public import LeanNext.SmallBridgeFans
public import LeanNext.SmallBridgeColumns

/-! For cores meeting the root, every repeated label at a fixed
step is in just one core residue. Charge the second occurrence to
four times the missing degree of the first. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeRoot
open Finset WorstPoint Holes CoverGraph CloseRows ShortBound
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {F G A : Family} {B Y : Block} {c u a : ℤ}

def count (n : ℕ) (A : Family) (d : ℕ) :=
  (Holes.allowed n A d).card + (SevenBridge.marks n 6 d 1 A).card

theorem per_step (data : Data n 6 A G a) (all : ∀ S ∈ G, c ∈ core S)
    {d : ℕ} (hd : 0 < d) : (atStep G 1 d).card ≤ count n A d := by
  let H := atStep G 1 d
  let Z := Holes.allowed n A d
  let M := SevenBridge.marks n 6 d 1 A
  have sub : H ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have h : Batch n 6 1 d Z H := by
    have ht := data.make (by decide : 3*1+2 ≤ 6) hd
    rwa [show 6-2*(1:ℕ)-3 = 1 by decide,one_mul] at ht
  have base : Hit.Base H 1 :=
    ⟨{c},(card_singleton _).le,fun _ hs => ⟨c,mem_singleton_self _,all _ (sub hs)⟩⟩
  have col : column H d c = H := Subset.antisymm (column_sub ..)
    (fun S hs => h.entry hs (all S (sub hs)))
  have per (x : ℤ) (_ : x ∈ Z) : (fans H x).card ≤ 1+(if x ∈ M then 1 else 0) := by
    have bound := Hit.witness_fan h base x
    by_cases many : 1 < (fans H x).card
    · have pos : 1 < (fans (column H d c) x).card := by rwa [col]
      have mark : x ∈ M := SmallBridgeFans.repeat_mark (j := 1) data h sub le_rfl c pos
      rw [ite_eq_left mark]
      omega
    omega
  have sum := sum_le_sum per
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole,Nat.cast_id] at sum
  have inc : Z.filter (fun x => x ∈ M) ⊆ M := fun _ hx => (mem_filter.mp hx).2
  apply le_trans _ (sum.trans (Nat.add_le_add_left (card_le_card inc) _))
  apply count_cover (fans H)
  intro S hs
  obtain ⟨x,hx⟩ := card_pos.mp (h.positive hs)
  exact ⟨x,h.labels hs hx,mem_filter.mpr ⟨hs,hx⟩⟩

theorem root_near (data : Data n 6 A G a) (all : ∀ S ∈ G, c ∈ core S) :
    20*(near G 1).card ≤ 17*deficit n A := by
  have cover := data.range_cover (by decide : 3*1+2 ≤ 6)
  change (near G 1).card ≤ ∑ i ∈ range (n/4), (atStep G 1 (i+1)).card at cover
  have bill := cover.trans (sum_le_sum fun j _ => per_step data all (Nat.succ_pos j))
  simp only [count,sum_add_distrib] at bill
  have second := SevenBridge.sum_marks A n 1 (n/4) (le_rfl : 6 ≤ 6)
  change (∑ i ∈ range (n/4), (SevenBridge.marks n 6 (i+1) 1 A).card) ≤
    ∑ i ∈ range (n/5), (Holes.allowed n A (4*(i+1))).card at second
  have lev1 := Atoll.levels data.atlas 1 (n/4)
  have lev2 := Atoll.levels data.atlas 4 (n/5)
  simp only [one_mul] at lev1
  let o := (exterior n A).card
  have area : o*(2*n) ≤ deficit n A + o^2 := by
    have hs := data.atlas.space
    have hc := data.atlas.cut
    have hb : o*(2*n-o) ≤ deficit n A := by unfold o; omega
    rw [Nat.mul_sub] at hb
    rw [sq]
    omega
  have totals := Nat.mul_le_mul_right o (show 40*(n/4)+40*(n/5) ≤ 18*n by omega)
  unfold o at *
  linarith only [area,bill,second,lev1,lev2,totals,sq_nonneg (exterior n A).card]

theorem root_clip (data : Data n 6 A G a) (c : ℤ) :
    40*G.card ≤ 20*PairRay.Hit.totalHit {c} G 2 + 17*deficit n A := by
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
  linarith only [eq,root_near h all]

theorem root_bound (w : Witness F n c B) (r : Second F c u Y)
    (six : Y.card = 6) (hi : n ≤ 368) :
    40*(crooked (through F c)).card ≤ 10*SmallHeight.rootPrice n B.card +
      17*deficit n (ordinary F) := by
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
  change 40*R.card ≤ _
  unfold SmallHeight.rootPrice
  omega

end
end Conjectures.Erdos272.Middle.SmallBridgeRoot
