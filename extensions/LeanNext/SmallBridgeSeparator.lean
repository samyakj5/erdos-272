module

public import LeanNext.SmallBridgeColumns
public import LeanNext.SmallBridgeFans

/-! Pay all four multiplicity levels from a common set of labels.
The later levels stop once there is no room for the repeated cores. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightSeparatorCost
open Finset WorstPoint Holes CloseRows ShortBound
open SevenBridge (overhead tangent priced)
open scoped Classical BigOperators
noncomputable section

variable {n k d b m : ℕ} {G A F : Family} {Z D B Y : Block} {a c u : ℤ}

def layers (n k d : ℕ) :=
  1+(if d ≤ SevenBridge.limit n k 1 then 1 else 0) +
    (if d ≤ SevenBridge.limit n k 2 then 1 else 0) +
    (if d ≤ SevenBridge.limit n k 3 then 1 else 0)

theorem step (l : Data n k A G a) (base : Hit.Base G b)
    (lo : 6 ≤ k) (hd : 0 < d) (cover : ∀ S ∈ near G 1, fringe S ⊆ Z) :
    (atStep G 1 d).card ≤ Z.card * layers n k d + 6 + 2*(b-2) := by
  have h : Batch n k 1 d Z (atStep G 1 d) := by
    have ht := l.make (by omega : 3*1+2 ≤ k) hd
    exact ⟨ht.good,ht.inside,ht.long,ht.step_pos,ht.size,ht.line,ht.count,ht.positive,
      fun S hs => cover S (mem_filter.mp hs).1⟩
  have sub : atStep G 1 d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have cap := Hit.witness_fan h (base.sub sub)
  have bill (x : ℤ) (_ : x ∈ Z) (r : ℤ) :
      min 4 (fans (column (atStep G 1 d) d r) x).card ≤ layers n k d := by
    have pay (j : ℕ) :
        min (j+1) (fans (column (atStep G 1 d) d r) x).card ≤
          min j (fans (column (atStep G 1 d) d r) x).card +
            (if d ≤ SevenBridge.limit n k j then 1 else 0) := by
      by_cases many : j < (fans (column (atStep G 1 d) d r) x).card
      · have pos := SmallBridgeFans.repeat_mark l h sub lo r many
        by_cases fit : d ≤ SevenBridge.limit n k j
        · rw [ite_eq_left fit]
          omega
        rw [SevenBridge.marks,ite_eq_right fit] at pos
        exact False.elim (notMem_empty _ pos)
      omega
    have := pay 1
    have := pay 2
    have := pay 3
    unfold layers
    omega
  simpa only [sum_const,smul_eq_mul] using priced h cap (fun _ => layers n k d) bill

private theorem cutoff (m t : ℕ) :
    (∑ i ∈ range m, if i+1 ≤ t then 1 else (0:ℕ)) ≤ t := by
  rw [sum_boole,Nat.cast_id]
  exact (card_le_card (show (range m).filter (fun i => i+1 ≤ t) ⊆ range t from
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range t)

theorem count (l : Data n k A G a) (base : Hit.Base G b) (lo : 6 ≤ k)
    (cover : ∀ S ∈ near G 1, fringe S ⊆ Z) :
    (near G 1).card ≤ Z.card*SevenBridge.steps n k + (6+2*(b-2))*(n/(k-2)) := by
  have all := l.range_cover (by omega : 3*1+2 ≤ k)
  rw [show k-1-1 = k-2 by omega] at all
  have total := all.trans (sum_le_sum fun i _ => step l base lo (Nat.succ_pos i) cover)
  have budget : (∑ i ∈ range (n/(k-2)), layers n k (i+1)) ≤ SevenBridge.steps n k := by
    simp only [layers,sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_range,SevenBridge.steps]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (cutoff _ _) _)
      (cutoff _ _)) (cutoff _ _)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_range] at total
  linarith only [total,Nat.mul_le_mul_left Z.card budget]

theorem clip (l : Data n k A G a) (size : D.card ≤ b) (low : 6 ≤ k)
    (cover : ∀ S ∈ near G 1, fringe S ⊆ Z) :
    4*G.card ≤ 2*PairRay.Hit.totalHit D G 2 + overhead n k b +
      2*SevenBridge.steps n k*Z.card := by
  let P := PairRay.Hit.touching D G
  have sub : P ⊆ G := filter_subset ..
  have ext : P ∪ A ⊆ G ∪ A := union_subset_union sub Subset.rfl
  have h : Data n k A P a := ⟨l.atlas,l.inside.sub ext,l.good.sub ext,
    fun _ hs => l.crooked (sub hs),fun _ hs => l.big (sub hs)⟩
  have base : Hit.Base P b := ⟨D,size,fun _ hs => (mem_filter.mp hs).2⟩
  have empty : near P 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun S hs => by
    obtain ⟨hs,sz⟩ := mem_filter.mp hs
    exact (h.fringe (by omega) hs).not_ge sz
  have eq : PairRay.Hit.totalHit D G 2 + (near P 1).card = 2*G.card := by
    have split := PairRay.Hit.split l (by omega : 3*2 ≤ k+1) D
    change PairRay.Hit.totalHit D G 2 + (∑ i ∈ range 2, (near P i).card) = _ at split
    simpa only [sum_range_succ,sum_range_zero,empty,card_empty,zero_add] using split
  have small : ∀ S ∈ near P 1, fringe S ⊆ Z := by
    intro S hs
    obtain ⟨hs,sz⟩ := mem_filter.mp hs
    exact cover _ (mem_filter.mpr ⟨sub hs,sz⟩)
  have bill := count h base low small
  unfold overhead
  linarith only [bill,eq,Nat.zero_le (tangent k)]

theorem away {F : Family} {n : ℕ} {c x : ℤ} {W Y Z : Block}
    (w : Witness F n c W) (r : Second F c x Y) (lt : Y.card < W.card)
    (room : 2*Y.card ≤ n) (hi : n ≤ 368) (lo : 6 ≤ W.card)
    (cover : ∀ S ∈ near (gaps F c) 1, fringe S ⊆ Z) :
    4*(gaps F c).card ≤ 2*SmallHeight.secondPrice n (Y.card-1) +
      SevenBridge.overhead n W.card (Y.card-1) + 2*SevenBridge.steps n W.card*Z.card := by
  have sub : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
  have miss (S : Block) (hs : S ∈ gaps F c) : c ∉ S :=
    (mem_avoids.mp (mem_crooked.mp hs).1).2
  have hc : c ∈ Y := by
    by_contra no
    exact lt.not_ge (w.lower _ (mem_avoids.mpr ⟨(mem_avoids.mp r.misses).1,no⟩))
  have size : (Y.erase c).card ≤ Y.card-1 := (card_erase_of_mem hc).le
  obtain ⟨a,data⟩ := w.data
  have bill := clip data size lo cover
  have hd := PairRay.Channel.rates hi (by decide : 2 ≤ 2) (by decide)
  have cost := PairRay.Ridge.rest hd w r sub miss lt le_rfl (by omega)
  have bound : PairRay.Hit.totalHit (Y.erase c) (gaps F c) 2 ≤ SmallHeight.secondPrice n (Y.card-1) := by
    change PairRay.Hit.totalHit (Y.erase c) (gaps F c) 2 + (Y.card-1)^3 ≤
      (Y.card-1)*((Y.card-1)*(n+3)+24) at cost
    unfold SmallHeight.secondPrice
    omega
  exact bill.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ bound) _) _)

end
end Conjectures.Erdos272.Middle.HeightSeparatorCost
