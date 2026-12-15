module

public import LeanNext.SmallHeightFans
public import Conjectures.Erdos272.ReduceMomentHidden

/-! When the ordinary union is the whole board, the missing partners
of any position form one interval. This improves the available step
coefficient from k-5 to k-4, and permits cutoff five. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset Holes CloseRows ShortBound
open scoped Classical BigOperators
noncomputable section

variable {n k b d : ℕ} {A G : Family} {S Z D : Block} {a z : ℤ}

theorem solid_away (h : Atlas n A a) (full : board n ⊆ region A) (hz : z ∈ board n) :
    Solid (away n A z) := by
  intro x y u hx hy left right
  obtain ⟨xb,xm⟩ := mem_away.mp hx
  obtain ⟨yb,ym⟩ := mem_away.mp hy
  have first := h.across (full hz) (full xb) xm
  have last := h.across (full hz) (full yb) ym
  refine mem_away.mpr ⟨solid_board n xb yb left right,?_⟩
  intro I hi zi ui
  rcases le_total z a with le | ge
  · exact xm I hi zi (segment (h.line hi) zi ui (by omega) left)
  exact ym I hi zi (segment (h.line hi) ui zi right (by omega))

theorem inner_batch (data : Data n k A G a) (full : board n ⊆ region A)
    (lo : 5 ≤ k) (hd : 0 < d) :
    Batch n k 1 d (Holes.allowed n A ((k-4)*d)) (atStep G 1 d) := by
  have h := data.make (by omega : 3*1+2 ≤ k) hd
  refine ⟨h.good,h.inside,h.long,h.step_pos,h.size,h.line,h.count,h.positive,?_⟩
  intro S hs z hz
  have sub : atStep G 1 d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have zb := h.inside hs (mem_sdiff.mp hz).1
  have outside := outside_card data.good data.inside subset_union_right
    (fun _ hi => data.atlas.line hi) (mem_union_left _ (sub hs)) (data.crooked (sub hs))
    (core_longest (h.ne hs)) (h.line hs) hz
  change _ ≤ (fringe S).card + 1 at outside
  have split := card_sdiff_add_card_inter (core S) (away n A z)
  have length := core_card S
  have size := h.size hs
  have few : (fringe S).card ≤ 1 := h.count hs
  have many : k-4+1 ≤ (core S ∩ away n A z).card := by omega
  have grid : SameGrid (core S) d := fun _ _ => (h.line hs).divides
  have count := count_residue (solid_away data.atlas full zb)
    (grid.sub (inter_subset_left (s₂ := away n A z))) inter_subset_right hd
  have bill := (Nat.mul_le_mul_right d many).trans count
  rw [add_mul,one_mul] at bill
  exact mem_allowed.mpr ⟨zb,by omega⟩

theorem inner_near (data : Data n k A G a) (base : Hit.Base G b)
    (empty : (exterior n A).card = 0) (lo : 5 ≤ k) :
    (k-4)*(near G 1).card ≤ 2*deficit n A + 2*(b-2)*(k-4)*(n/(k-2)) := by
  have full : board n ⊆ region A := by
    intro x xb
    by_contra out
    have pos : 0 < (exterior n A).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨xb,out⟩⟩
    omega
  have cover := data.range_cover (by omega : 3*1+2 ≤ k)
  rw [show k-1-1 = k-2 by omega] at cover
  have per (j : ℕ) (_ : j ∈ range (n/(k-2))) :
      (atStep G 1 (j+1)).card ≤
      4*(Holes.allowed n A ((k-4)*(j+1))).card + 2*(b-2) := by
    have s : atStep G 1 (j+1) ⊆ G := (filter_subset ..).trans (filter_subset ..)
    exact fan_bound (inner_batch data full lo (Nat.succ_pos j)) (base.sub s)
  have total := cover.trans (sum_le_sum per)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_range] at total
  have paid := Slope.levels data.atlas (k-4) (n/(k-2))
  rw [empty,mul_zero,add_zero] at paid
  linarith only [Nat.mul_le_mul_left (k-4) total,paid]

theorem inner_clip (data : Data n k A G a) (size : D.card ≤ b)
    (empty : (exterior n A).card = 0) (lo : 5 ≤ k) :
    (k-4)*(2*G.card) ≤ (k-4)*PairRay.Hit.totalHit D G 2 +
      (2*deficit n A + 2*(b-2)*(k-4)*(n/(k-2))) := by
  let P := PairRay.Hit.touching D G
  have sub : P ⊆ G := filter_subset ..
  have ext : P ∪ A ⊆ G ∪ A := union_subset_union sub Subset.rfl
  have h : Data n k A P a := ⟨data.atlas,data.inside.sub ext,data.good.sub ext,
    fun _ hs => data.crooked (sub hs),fun _ hs => data.big (sub hs)⟩
  have base : Hit.Base P b := ⟨D,size,fun _ hs => (mem_filter.mp hs).2⟩
  have none : near P 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun S hs => by
    obtain ⟨hs,sz⟩ := mem_filter.mp hs
    exact (h.fringe (by omega) hs).not_ge sz
  have eq : PairRay.Hit.totalHit D G 2 + (near P 1).card = 2*G.card := by
    have split := PairRay.Hit.split data (by omega : 3*2 ≤ k+1) D
    change PairRay.Hit.totalHit D G 2 + (∑ i ∈ range 2, (near P i).card) = _ at split
    simpa only [sum_range_succ,sum_range_zero,none,card_empty,zero_add] using split
  rw [← eq,mul_add]
  exact Nat.add_le_add_left (inner_near h base empty lo) _

end
end Conjectures.Erdos272.Middle.SmallHeight
