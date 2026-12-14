module

public import LeanNext.ADNine

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular.
For a five-term progression through two fixed points, nine possible
index pairs would force the gap to be a multiple of six and at most 23.
All ten pairs force a multiple of twelve. Count the exceptional gaps
on both sides of the pivot. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADNineGap
open Finset WorstPoint CoverGraph
open scoped BigOperators Classical
noncomputable section

variable {F G : Family} {S W Y : Block} {x y c u : ℤ} {n : ℕ}

def positions : Pool := pairs (Ico (0:ℤ) 5)

def placed (x y : ℤ) (p : ℤ × ℤ) : Prop :=
  ∃ a d : ℤ, 1 ≤ a ∧ a+4*d ≤ 141 ∧ a+d*p.1 = x ∧ a+d*p.2 = y

def options (x y : ℤ) : Pool := positions.filter (placed x y)

theorem ten : positions.card = 10 := by decide +kernel

theorem all_pairs (large : 10 ≤ (options x y).card) (p : ℤ × ℤ) (hp : p ∈ positions) :
    placed x y p := by
  have he : options x y = positions := eq_of_subset_of_card_le (filter_subset ..) (ten.le.trans large)
  exact (mem_filter.mp (show p ∈ options x y by rwa [he])).2

theorem either (large : 9 ≤ (options x y).card) (p q : ℤ × ℤ)
    (hp : p ∈ positions) (hq : q ∈ positions) (ne : q ≠ p) :
    placed x y p ∨ placed x y q := by
  by_contra! h
  have sub : options x y ⊆ (positions.erase p).erase q := by
    intro i hi
    obtain ⟨hi,ok⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun e => h.2 (e ▸ ok),
      mem_erase.mpr ⟨fun e => h.1 (e ▸ ok),hi⟩⟩
  have cap := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hq⟩),card_erase_of_mem hp,ten] at cap
  omega

/-- Among three adjacent placements there are two beginning at
indices separated by at least two. Their combined width is at least
six times the gap. This excludes gaps 24 and larger. -/
theorem narrow (large : 9 ≤ (options x y).card) : 6*(y-x) ≤ 140 := by
  rcases either large (0,1) (3,4) (by decide) (by decide) (by decide) with left|right
  · obtain ⟨a,d,ha,hb,hx,hy⟩ := left
    rcases either large (2,3) (3,4) (by decide) (by decide) (by decide) with
      ⟨b,e,hb',hc,hx',hy'⟩|⟨b,e,hb',hc,hx',hy'⟩ <;>
      norm_num at hx hy hx' hy' <;> omega
  obtain ⟨a,d,ha,hb,hx,hy⟩ := right
  rcases either large (0,1) (1,2) (by decide) (by decide) (by decide) with
    ⟨b,e,hb',hc,hx',hy'⟩|⟨b,e,hb',hc,hx',hy'⟩ <;>
    norm_num at hx hy hx' hy' <;> omega

theorem count (lt : x < y) :
    (options x y).card ≤ 8 +
      (if y-x=6 ∨ y-x=12 ∨ y-x=18 then 1 else 0) + (if y-x=12 then 1 else 0) := by
  have cap : (options x y).card ≤ 10 := (card_le_card (filter_subset ..)).trans ten.le
  by_cases large : 9 ≤ (options x y).card
  case neg => omega
  have size := narrow large
  have even : (2:ℤ) ∣ y-x := by
    rcases either large (0,2) (1,3) (by decide) (by decide) (by decide) with
      ⟨a,d,_,_,hx,hy⟩|⟨a,d,_,_,hx,hy⟩ <;> norm_num at hx hy <;> omega
  have thirds : (3:ℤ) ∣ y-x := by
    rcases either large (0,3) (1,4) (by decide) (by decide) (by decide) with
      ⟨a,d,_,_,hx,hy⟩|⟨a,d,_,_,hx,hy⟩ <;> norm_num at hx hy <;> omega
  have fourth : 10 ≤ (options x y).card → (4:ℤ) ∣ y-x := by
    intro high
    obtain ⟨a,d,_,_,hx,hy⟩ := all_pairs high (0,4) (by decide)
    norm_num at hx hy
    omega
  split_ifs <;> omega

theorem fixed (hb : Inside 141 G) (lt : x < y) (hx : Star G x) (hy : Star G y)
    (ha : ∀ S ∈ G, AP S) (hk : ∀ S ∈ G, S.card = 5) :
    G.card ≤ (options x y).card := by
  apply count_cert (fun S p => pix (lo S) (step S) p.1 = x ∧ pix (lo S) (step S) p.2 = y)
  · intro S hs
    obtain ⟨p,hp,h1,h2⟩ := index_pair (ha S hs) (hx hs) (hy hs) lt (hk S hs)
    have line := (ha S hs).line
    obtain ⟨lo',hi',_⟩ := line.bounds (hb hs)
    have width := line.width
    rw [hk S hs] at width
    norm_num at width
    exact ⟨p,mem_filter.mpr ⟨hp,lo S,(step S : ℤ),lo',by omega,h1,h2⟩,h1,h2⟩
  intro S hs T ht p hp h1 h2
  exact pair_determines (ha S hs) (ha T ht) ((hk S hs).trans (hk T ht).symm)
    (mem_pairs.mp (mem_filter.mp hp).1).2.2 (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)

def near (c : ℤ) : Block := {c-6,c+6,c-12,c+12,c-18,c+18}
def middle (c : ℤ) : Block := {c-12,c+12}

theorem corrected (hb : Inside 141 G) (ne : c ≠ x) (hc : Star G c) (hx : Star G x)
    (ha : ∀ S ∈ G, AP S) (hk : ∀ S ∈ G, S.card = 5) :
    G.card ≤ 8 + (if x ∈ near c then 1 else 0) + (if x ∈ middle c then 1 else 0) := by
  rcases lt_or_gt_of_ne ne with h|h
  · have a : x ∈ near c ↔ x-c=6 ∨ x-c=12 ∨ x-c=18 := by
      simp only [near,mem_insert,mem_singleton]
      omega
    have b : x ∈ middle c ↔ x-c=12 := by simp only [middle,mem_insert,mem_singleton]; omega
    simp only [a,b]
    exact (fixed hb h hc hx ha hk).trans (count h)
  have a : x ∈ near c ↔ c-x=6 ∨ c-x=12 ∨ c-x=18 := by
    simp only [near,mem_insert,mem_singleton]
    omega
  have b : x ∈ middle c ↔ c-x=12 := by simp only [middle,mem_insert,mem_singleton]; omega
  simp only [a,b]
  exact (fixed hb h hx hc ha hk).trans (count h)

theorem five (w : Witness F 141 c W) (hm : 6 ≤ W.card) :
    ((regular F).filter fun S => S.card = 5).card ≤ W.card*8+8 := by
  let G := (regular F).filter fun S => S.card = 5
  have sub : G ⊆ F := (filter_subset ..).trans (regular_sub F)
  have star : Star G c := by
    intro S hs
    by_contra h
    have := w.lower S (mem_avoids.mpr ⟨sub hs,h⟩)
    have := (mem_filter.mp hs).2
    omega
  obtain ⟨hw,miss⟩ := mem_avoids.mp w.misses
  have cover : G.card ≤ ∑ x ∈ W, (through G x).card := by
    apply count_cover (through G)
    intro S hs
    obtain ⟨x,hx,hxs⟩ := w.good.hits hw (sub hs) (w.good.ne w.many hw)
    exact ⟨x,hx,mem_through.mpr ⟨hs,hxs⟩⟩
  have one (x : ℤ) (hx : x ∈ W) :
      (through G x).card ≤ 8 + (if x ∈ near c then 1 else 0) +
        (if x ∈ middle c then 1 else 0) := by
    have s := through_sub G x
    exact corrected (w.inside.sub (s.trans sub)) (fun e => miss (e ▸ hx))
      (star.sub s) (star_through G x)
      (fun _ hs => (mem_regular.mp (mem_filter.mp (s hs)).1).2.1)
      (fun _ hs => (mem_filter.mp (s hs)).2)
  have h := cover.trans (sum_le_sum one)
  simp only [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,nsmul_eq_mul,
    filter_mem_eq_inter] at h
  have a : (W ∩ near c).card ≤ 6 := by
    refine (card_le_card inter_subset_right).trans ?_
    unfold near
    iterate 5
      apply (card_insert_le ..).trans
      apply Nat.succ_le_succ
    exact (card_singleton _).le
  have b : (W ∩ middle c).card ≤ 2 := by
    refine (card_le_card inter_subset_right).trans ?_
    unfold middle
    exact (card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)
  change G.card ≤ W.card*8+8
  omega

theorem bound (w : Witness F 141 c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : W.card = 9) : F.card ≤ szabo 141 := by
  have h4 := ADNine.short_bound (k := 5) w (by decide) (by omega)
  have h5 := five w (by omega)
  have split : (smallProgressions F 6).card ≤ (smallProgressions F 5).card +
      ((regular F).filter fun S => S.card = 5).card := by
    apply count_union
    intro S hs
    obtain ⟨hr,hk'⟩ := mem_filter.mp hs
    by_cases h : S.card < 5
    · exact .inl (mem_filter.mpr ⟨hr,h⟩)
    exact .inr (mem_filter.mpr ⟨hr,by omega⟩)
  have h6 := ADNine.long_bound (k := 6) w (by decide)
  have pairs := ADNine.matching w r hk (by omega) (by omega)
  have partition := UnequalHigh.partition w r hk
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  have price : 1+ADNine.longCost 141 6 + 9 + 9*((5:ℕ).choose 3-4) + (9*8+8) +
      (4*(141-4)-4) ≤ 141+(141-1)/4+(141-1-9).choose 2 := by decide +kernel
  rw [hm] at h4 h5 pairs root
  unfold szabo
  omega

end
end Conjectures.Erdos272.Middle.ADNineGap
