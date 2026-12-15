module

public import Conjectures.Erdos272.DescentHitCount

/-!
At a fixed core step, at most one fringe label can appear five times.
For two such labels, remove up to two cores on each side containing
the opposite label. The surviving classes of at least three cores
cross-intersect. The latest core start is then common to the entire
opposite class, contrary to the two-core bound at one point.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset CloseRows ShortBound Holes
open scoped Classical BigOperators
noncomputable section

variable {n k d b : ℕ} {G A : Family} {Z D : Block} {x y a : ℤ}

private def without (G : Family) (x y : ℤ) :=
  (fans G x).filter (fun S => y ∉ core S)

private theorem survivors (h : Batch n k 1 d Z G) (hx : 5 ≤ (fans G x).card) (y : ℤ) :
    3 ≤ (without G x y).card := by
  have p := Hit.pair_fan h y x
  have eq : (here (fans G x) core y).card + (without G x y).card = (fans G x).card :=
    card_filter_add_card_filter_not _
  omega

private theorem sub_without (G : Family) (x y : ℤ) : without G x y ⊆ G :=
  (filter_subset ..).trans (filter_subset ..)

private theorem latest (h : Batch n k 1 d Z G) (ne : x ≠ y)
    (hy : 3 ≤ (without G y x).card) {S : Block} (hs : S ∈ without G x y)
    (hm : ∀ T ∈ without G y x, lo (core T) ≤ lo (core S)) : False := by
  have sg := sub_without G x y hs
  have sx := (mem_filter.mp (mem_filter.mp hs).1).2
  have sy := (mem_filter.mp hs).2
  have sf : (fringe S).card ≤ 1 := h.count sg
  have sub : without G y x ⊆ here (fans G y) core (lo (core S)) := by
    intro T ht
    have tg := sub_without G y x ht
    have ty := (mem_filter.mp (mem_filter.mp ht).1).2
    have tx := (mem_filter.mp ht).2
    have tf : (fringe T).card ≤ 1 := h.count tg
    obtain ⟨z,zs,zt⟩ := h.good.hits sg tg (h.ne sg)
    have zc : z ∈ core S := by
      by_contra no
      have eq := card_le_one.mp sf z (mem_sdiff.mpr ⟨zs,no⟩) x sx
      have zx : x ∈ T := eq ▸ zt
      exact ne (card_le_one.mp tf x (mem_sdiff.mpr ⟨zx,tx⟩) y ty)
    have zd : z ∈ core T := by
      by_contra no
      have eq := card_le_one.mp tf z (mem_sdiff.mpr ⟨zt,no⟩) y ty
      exact sy (eq ▸ zc)
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,h.first tg sg zd zc (hm T ht)⟩
  exact (by decide : ¬ (3:ℕ) ≤ 2) (hy.trans ((card_le_card sub).trans
    (Hit.pair_fan h (lo (core S)) y)))

theorem heavy_unique (h : Batch n k 1 d Z G)
    (hx : 5 ≤ (fans G x).card) (hy : 5 ≤ (fans G y).card) : x = y := by
  by_contra ne
  have p := survivors h hx y
  have q := survivors h hy x
  have pos : (without G x y ∪ without G y x).Nonempty :=
    (card_pos.mp (show 0 < (without G x y).card by omega)).mono subset_union_left
  obtain ⟨S,hs,hm⟩ := exists_max_image _ (fun S => lo (core S)) pos
  rcases mem_union.mp hs with hs | hs
  · exact latest h ne q hs (fun _ ht => hm _ (mem_union_right _ ht))
  exact latest h (Ne.symm ne) p hs (fun _ ht => hm _ (mem_union_left _ ht))

private theorem all_light (h : Batch n k 1 d Z G)
    (light : ∀ z, (fans G z).card ≤ 4) : G.card ≤ Z.card*4 := by
  apply le_trans _ (touch_card light Z)
  apply card_le_card
  intro S hs
  obtain ⟨z,hz⟩ := card_pos.mp (h.positive hs)
  exact mem_filter.mpr ⟨hs,z,h.labels hs hz,hz⟩

theorem fan_bound (h : Batch n k 1 d Z G) (base : Hit.Base G b) :
    G.card ≤ 4*Z.card + 2*(b-2) := by
  by_cases light : ∀ z, (fans G z).card ≤ 4
  · have := all_light h light
    omega
  push Not at light
  obtain ⟨x,hx⟩ := light
  let Q := G \ fans G x
  have sub : Q ⊆ G := sdiff_subset
  have small : ∀ y, (fans Q y).card ≤ 4 := by
    intro y
    by_contra! big
    have many : 5 ≤ (fans G y).card :=
      le_trans big (card_le_card (filter_subset_filter _ sub))
    have eq := heavy_unique h hx many
    obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (fans Q y).card by omega)
    obtain ⟨hs,sy⟩ := mem_filter.mp hs
    exact (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨sub hs,eq.symm ▸ sy⟩)
  have core := h.sub sub
  have rem : Batch n k 1 d (Z.erase x) Q := by
    refine ⟨core.good,core.inside,core.long,core.step_pos,core.size,core.line,
      core.count,core.positive,?_⟩
    intro S hs y hy
    refine mem_erase.mpr ⟨?_,core.labels hs hy⟩
    rintro rfl
    exact (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨sub hs,hy⟩)
  obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (fans G x).card by omega)
  have hz := h.labels (mem_filter.mp hs).1 (mem_filter.mp hs).2
  have cheap := all_light rem small
  rw [card_erase_of_mem hz] at cheap
  have pos := card_pos.mpr (show Z.Nonempty from ⟨x,hz⟩)
  have exp := Hit.witness_fan h base x
  have eq : Q.card + (fans G x).card = G.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  omega

theorem one_bound (data : Data n k A G a) (base : Hit.Base G b) (lo : 6 ≤ k) :
    (k-5)*(near G 1).card ≤
      2*deficit n A + 4*(k-5)*(n/(k-2))*(exterior n A).card + 2*(b-2)*(k-5)*(n/(k-2)) := by
  have cover := data.range_cover (by omega : 3*1+2 ≤ k)
  rw [show k-1-1 = k-2 by omega] at cover
  have per (j : ℕ) (_ : j ∈ range (n/(k-2))) :
      (atStep G 1 (j+1)).card ≤
      4*(Holes.allowed n A ((k-5)*(j+1))).card + 2*(b-2) := by
    have s : atStep G 1 (j+1) ⊆ G := (filter_subset ..).trans (filter_subset ..)
    have h := data.make (by omega : 3*1+2 ≤ k) (Nat.succ_pos j)
    rw [show k-2*1-3 = k-5 by omega] at h
    exact fan_bound h (base.sub s)
  have total := cover.trans (sum_le_sum per)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_range] at total
  have paid := Slope.levels data.atlas (k-5) (n/(k-2))
  linarith only [Nat.mul_le_mul_left (k-5) total,paid]

theorem clip_two (data : Data n k A G a) (size : D.card ≤ b) (lo : 6 ≤ k) :
    (k-5)*(2*G.card) ≤ (k-5)*(PairRay.Hit.totalHit D G 2) +
      (2*deficit n A + 4*(k-5)*(n/(k-2))*(exterior n A).card + 2*(b-2)*(k-5)*(n/(k-2))) := by
  let P := PairRay.Hit.touching D G
  have sub : P ⊆ G := filter_subset ..
  have ext : P ∪ A ⊆ G ∪ A := union_subset_union sub Subset.rfl
  have h : Data n k A P a := ⟨data.atlas,data.inside.sub ext,data.good.sub ext,
    fun _ hs => data.crooked (sub hs),fun _ hs => data.big (sub hs)⟩
  have base : Hit.Base P b := ⟨D,size,fun _ hs => (mem_filter.mp hs).2⟩
  have empty : near P 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun S hs => by
    obtain ⟨hs,sz⟩ := mem_filter.mp hs
    exact (h.fringe (by omega) hs).not_ge sz
  have eq : PairRay.Hit.totalHit D G 2 + (near P 1).card = 2*G.card := by
    have split := PairRay.Hit.split data (by omega : 3*2 ≤ k+1) D
    change PairRay.Hit.totalHit D G 2 + (∑ i ∈ range 2, (near P i).card) = _ at split
    simpa only [sum_range_succ,sum_range_zero,empty,card_empty,zero_add] using split
  rw [← eq,mul_add]
  exact Nat.add_le_add_left (one_bound h base lo) _

end
end Conjectures.Erdos272.Middle.SmallHeight
