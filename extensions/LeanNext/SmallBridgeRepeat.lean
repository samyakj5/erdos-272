module

public import LeanNext.SevenBridgeRates

/-! On a fixed step, labels occurring three times in a given core
residue occupy a single common residue, with at most one exceptional
label. Excluding opposite hits leaves at least one member on each side.
Without either opposite hit, the latest core start would be on three
cores with the same fringe label. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeFans
open Finset CloseRows ShortBound Holes
open SevenBridge (res res_eq)
open scoped Classical BigOperators
noncomputable section

variable {n k d j : ℕ} {G : Family} {Z S T : Block} {x y r s a : ℤ} {A : Family}

def triple (G : Family) (d : ℕ) (x : ℤ) : Prop :=
  ∃ r, 3 ≤ (fans (column G d r) x).card

private theorem survivor (h : Batch n k 1 d Z G)
    (hx : 3 ≤ (fans (column G d r) x).card) (y : ℤ) :
    ∃ S ∈ fans (column G d r) x, y ∉ core S := by
  by_contra! no
  have sub : fans (column G d r) x ⊆ here (fans (column G d r) x) core y :=
    fun _ hs => mem_filter.mpr ⟨hs,no _ hs⟩
  have cap := Hit.pair_fan (h.sub (column_sub G d r)) y x
  have := card_le_card sub
  omega

private theorem column_eq (hs : S ∈ column G d r) :
    res d S = r % (d : ℤ) :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (mem_column.mp hs).2)

private theorem meet (h : Batch n k 1 d Z G) (ne : x ≠ y)
    (hs : S ∈ fans (column G d r) x) (ht : T ∈ fans (column G d s) y)
    (hsy : y ∉ core S) (htx : x ∉ core T) : ∃ z ∈ core S, z ∈ core T := by
  obtain ⟨sc,sx⟩ := mem_filter.mp hs
  obtain ⟨tc,ty⟩ := mem_filter.mp ht
  have sg := column_sub _ _ _ sc
  have tg := column_sub _ _ _ tc
  have sf : (fringe S).card ≤ 1 := h.count sg
  have tf : (fringe T).card ≤ 1 := h.count tg
  obtain ⟨z,zs,zt⟩ := h.good.hits sg tg (h.ne sg)
  have zc : z ∈ core S := by
    by_contra no
    have eq := card_le_one.mp sf z (mem_sdiff.mpr ⟨zs,no⟩) x sx
    have zx : x ∈ T := eq ▸ zt
    exact ne (card_le_one.mp tf x (mem_sdiff.mpr ⟨zx,htx⟩) y ty)
  have zd : z ∈ core T := by
    by_contra no
    have eq := card_le_one.mp tf z (mem_sdiff.mpr ⟨zt,no⟩) y ty
    exact hsy (eq ▸ zc)
  exact ⟨z,zc,zd⟩

theorem same (h : Batch n k 1 d Z G) (ne : x ≠ y)
    (hx : 3 ≤ (fans (column G d r) x).card)
    (hy : 3 ≤ (fans (column G d s) y).card) : r % (d : ℤ) = s % (d : ℤ) := by
  obtain ⟨S,hs,hsy⟩ := survivor h hx y
  obtain ⟨T,ht,htx⟩ := survivor h hy x
  obtain ⟨z,zs,zt⟩ := meet h ne hs ht hsy htx
  have sc := (mem_filter.mp hs).1
  have tc := (mem_filter.mp ht).1
  rw [← column_eq sc,← column_eq tc,
      res_eq h (column_sub _ _ _ sc) zs,res_eq h (column_sub _ _ _ tc) zt]

private theorem latest (h : Batch n k 1 d Z G) (ne : x ≠ y)
    (hy : 3 ≤ (fans (column G d s) y).card) (hs : S ∈ fans (column G d r) x)
    (ny : r % (d : ℤ) ≠ y % (d : ℤ)) (nx : s % (d : ℤ) ≠ x % (d : ℤ))
    (last : ∀ T ∈ fans (column G d s) y, lo (core T) ≤ lo (core S)) : False := by
  have sc := (mem_filter.mp hs).1
  have sg := column_sub _ _ _ sc
  have sy : y ∉ core S := fun hy => ny ((column_eq sc).symm.trans (res_eq h sg hy))
  have sub : fans (column G d s) y ⊆ here (fans (column G d s) y) core (lo (core S)) := by
    intro T ht
    have tc := (mem_filter.mp ht).1
    have tg := column_sub _ _ _ tc
    have tx : x ∉ core T := fun hx => nx ((column_eq tc).symm.trans (res_eq h tg hx))
    obtain ⟨z,zs,zt⟩ := meet h ne hs ht sy tx
    exact mem_filter.mpr ⟨ht,h.first tg sg zt zs (last T ht)⟩
  have cap := Hit.pair_fan (h.sub (column_sub G d s)) (lo (core S)) y
  have := card_le_card sub
  omega

def off (G : Family) (d : ℕ) (x : ℤ) : Prop :=
  ∃ r, 3 ≤ (fans (column G d r) x).card ∧ r % (d : ℤ) ≠ x % (d : ℤ)

theorem unique (h : Batch n k 1 d Z G) (hx : off G d x) (hy : off G d y) : x = y := by
  by_contra ne
  obtain ⟨r,hx,nx⟩ := hx
  obtain ⟨s,hy,ny⟩ := hy
  have eq := same h ne hx hy
  have pos : (fans (column G d r) x ∪ fans (column G d s) y).Nonempty :=
    (card_pos.mp (show 0 < (fans (column G d r) x).card by omega)).mono subset_union_left
  obtain ⟨S,hs,hm⟩ := exists_max_image _ (fun S => lo (core S)) pos
  rcases mem_union.mp hs with hs|hs
  · exact latest h ne hy hs (fun e => ny (eq.symm.trans e)) (fun e => nx (eq.trans e)) (fun _ ht => hm _ (mem_union_right _ ht))
  exact latest h (Ne.symm ne) hx hs (fun e => nx (eq.trans e)) (fun e => ny (eq.symm.trans e)) (fun _ ht => hm _ (mem_union_left _ ht))

theorem marked_grid (h : Batch n k 1 d Z G) (M : Block) :
    SameGrid (M.filter (fun x => triple G d x ∧ ¬off G d x)) d := by
  intro x y hx hy
  by_cases e : x = y
  · rw [e,sub_self]
    exact dvd_zero _
  obtain ⟨⟨r,hx⟩,nx⟩ := (mem_filter.mp hx).2
  obtain ⟨⟨s,hy⟩,ny⟩ := (mem_filter.mp hy).2
  have ex : r % (d : ℤ) = x % (d : ℤ) := Classical.byContradiction fun hn => nx ⟨r,hx,hn⟩
  have ey : s % (d : ℤ) = y % (d : ℤ) := Classical.byContradiction fun hn => ny ⟨s,hy,hn⟩
  apply Int.dvd_of_emod_eq_zero
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  rw [← ex,← ey,same h e hx hy]

def charge (n k d j : ℕ) (A : Family) :=
  min (SevenBridge.marks n k d j A).card ((SevenBridge.marks n k d j A).card / d + 3)

theorem marked_bound (atlas : Atlas n A a) (h : Batch n k 1 d Z G) (j : ℕ) :
    ((SevenBridge.marks n k d j A).filter (triple G d)).card ≤ charge n k d j A := by
  let M := SevenBridge.marks n k d j A
  let V := M.filter (fun x => triple G d x ∧ ¬off G d x)
  have rare : (M.filter (off G d)).card ≤ 1 :=
    card_le_one.mpr fun _ hx _ hy => unique h (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have total : (M.filter (triple G d)).card ≤ V.card + (M.filter (off G d)).card := by
    apply count_union
    intro x hx
    obtain ⟨xm,xt⟩ := mem_filter.mp hx
    by_cases xo : off G d x
    · exact .inr (mem_filter.mpr ⟨xm,xo⟩)
    exact .inl (mem_filter.mpr ⟨xm,xt,xo⟩)
  have sub : V ⊆ M := filter_subset ..
  have bound : V.card*d ≤ M.card+2*d := by
    unfold M at sub ⊢
    unfold SevenBridge.marks at sub ⊢
    split at sub
    next yes =>
      rw [ite_eq_left yes]
      exact atlas.per_grid (marked_grid h M) h.step_pos sub
    next no =>
      have := card_le_card sub
      rw [card_empty] at this
      rw [show V.card = 0 by omega,zero_mul]
      exact Nat.zero_le _
  have part : V.card-2 ≤ M.card/d := (Nat.le_div_iff_mul_le h.step_pos).mpr (by
    rw [Nat.sub_mul]
    omega)
  refine le_min (card_filter_le ..) ?_
  change (M.filter (triple G d)).card ≤ M.card/d + 3
  omega

end
end Conjectures.Erdos272.Middle.SmallBridgeFans
