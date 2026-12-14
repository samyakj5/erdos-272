module

public import Conjectures.Erdos272.WorstPoint
public import Mathlib.Data.Nat.Sqrt

/-! The geometry identity (lg:geometry) and the cut from both ends following it
in large.tex, lines 2524–2550. We use the actual union, endpoint rectangle and
uncovered cells of Holes.Atlas. Only the additional covered but absent cells
are needed to turn the endpoint inequality into an equality. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.IntervalCells
open Finset Holes
open scoped Classical
noncomputable section

variable {A F : Family} {n j : ℕ} {p : ℤ} {q : Pair}

def leftArm (A : Family) (p : ℤ) := ((region A).filter (· ≤ p)).card
def rightArm (A : Family) (p : ℤ) := ((region A).filter (p ≤ ·)).card

def endpoints (A : Family) : Pool := A.image (fun I => (lo I, hi I))

def marked (A : Family) (p : ℤ) : Pool := pieces (region A) p \ Holes.holes A

/-- The cells counted by e. Membership is tested in the ordinary collection A. -/
def absent (A : Family) (p : ℤ) : Pool := marked A p \ endpoints A

theorem marked_iff :
    q ∈ marked A p ↔ q ∈ pieces (region A) p ∧ ∃ I ∈ A, q.1 ∈ I ∧ q.2 ∈ I := by
  constructor
  · intro h
    obtain ⟨hc, hn⟩ := mem_sdiff.mp h
    obtain ⟨hx, hy⟩ := mem_product.mp hc
    obtain ⟨hx, hl⟩ := mem_filter.mp hx
    obtain ⟨hy, hr⟩ := mem_filter.mp hy
    refine ⟨hc, ?_⟩
    by_contra he
    exact hn (Holes.mem_holes.mpr ⟨hx, hy, hl.trans hr, fun I hi hu hv => he ⟨I, hi, hu, hv⟩⟩)
  rintro ⟨hc, I, hi, hx, hy⟩
  exact mem_sdiff.mpr ⟨hc, fun hm => (Holes.mem_holes.mp hm).2.2.2 I hi hx hy⟩

theorem endpoints_iff (h : Atlas n A p) (hq : q.1 ≤ q.2) :
    q ∈ endpoints A ↔ Icc q.1 q.2 ∈ A := by
  constructor
  · intro he
    obtain ⟨I, hI, rfl⟩ := mem_image.mp he
    change Icc (lo I) (hi I) ∈ A
    rwa [← (h.line hI).interval]
  intro hi
  have hl : q.1 ∈ Icc q.1 q.2 := mem_Icc.mpr ⟨le_rfl, hq⟩
  have hr : q.2 ∈ Icc q.1 q.2 := mem_Icc.mpr ⟨hq, le_rfl⟩
  have he := (h.line hi).ne
  refine mem_image.mpr ⟨_, hi, Prod.ext ?_ ?_⟩
  · exact le_antisymm (lo_le hl) (mem_Icc.mp (lo_mem he)).1
  exact le_antisymm (mem_Icc.mp (hi_mem he)).2 (le_hi hr)

theorem absent_iff (h : Atlas n A p) :
    q ∈ absent A p ↔ q ∈ marked A p ∧ Icc q.1 q.2 ∉ A := by
  have hle (hm : q ∈ marked A p) : q.1 ≤ q.2 := by
    obtain ⟨hx, hy⟩ := mem_product.mp (marked_iff.mp hm).1
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2
  rw [absent, mem_sdiff]
  exact ⟨fun u => ⟨u.1, fun e => u.2 ((endpoints_iff h (hle u.1)).mpr e)⟩,
    fun u => ⟨u.1, fun e => u.2 ((endpoints_iff h (hle u.1)).mp e)⟩⟩

/-- A pivot of the whole family gives an atlas for its ordinary members. -/
theorem ordinary_atlas (hb : Inside n F) (hp : Pivot F p) :
    Atlas n (WorstPoint.ordinary F) p := by
  have sub : WorstPoint.ordinary F ⊆ F := step_sub (A := regular F) Subset.rfl 1
  have line : ∀ I ∈ WorstPoint.ordinary F, Line I 1 :=
    fun _ hi => byStep_line (F := F) Subset.rfl hi
  refine ⟨hb.sub sub, fun _ hi => line _ hi, ?_⟩
  intro I hi
  rw [(line _ hi).interval]
  exact mem_Icc.mpr (hp (sub hi))

/-- Even an actual singleton or pair of F, if covered, counts toward e. -/
theorem short_absent (hb : Inside n F) (hp : Pivot F p)
    (hm : q ∈ marked (WorstPoint.ordinary F) p) (hs : q.2 ≤ q.1 + 1) :
    q ∈ absent (WorstPoint.ordinary F) p := by
  refine (absent_iff (ordinary_atlas hb hp)).mpr ⟨hm, ?_⟩
  intro hi
  have ht := (mem_regular.mp (mem_byStep.mp hi).1).2.2
  rw [Int.card_Icc] at ht
  omega

/-- Every pivot cell is an actual interval, an uncovered cell, or a
covered cell missing from A. The three cases are disjoint. -/
theorem rectangle (h : Atlas n A p) :
    A.card + (Holes.holes A).card + (absent A p).card = leftArm A p * rightArm A p := by
  have hinj : (endpoints A).card = A.card := by
    apply card_image_of_injOn
    intro S hs T ht he
    exact (h.line hs).ext (h.line ht) (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hsub : endpoints A ⊆ marked A p := by
    intro r hr
    obtain ⟨I, hi, rfl⟩ := mem_image.mp hr
    have hl := lo_mem (h.line hi).ne
    have hu := hi_mem (h.line hi).ne
    refine marked_iff.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, I, hi, hl, hu⟩
    · exact mem_filter.mpr ⟨mem_region.mpr ⟨I, hi, hl⟩, lo_le (h.centre hi)⟩
    exact mem_filter.mpr ⟨mem_region.mpr ⟨I, hi, hu⟩, le_hi (h.centre hi)⟩
  have hun : Holes.holes A ⊆ pieces (region A) p := by
    intro r hr
    obtain ⟨hx, hy, _⟩ := Holes.mem_holes.mp hr
    obtain ⟨hl, hu⟩ := h.straddle hr
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hx, hl.le⟩, mem_filter.mpr ⟨hy, hu.le⟩⟩
  have hmissing := card_sdiff_add_card_eq_card hsub
  change (absent A p).card + (endpoints A).card = (marked A p).card at hmissing
  have htotal := card_sdiff_add_card_eq_card hun
  change (marked A p).card + (Holes.holes A).card = (pieces (region A) p).card at htotal
  rw [pieces, card_product] at htotal
  unfold leftArm rightArm
  omega

/-- The union of a nonempty ordinary family fills its endpoint interval. -/
theorem arms (h : Atlas n A p) (he : (region A).Nonempty) :
    leftArm A p = (p + 1 - lo (region A)).toNat ∧
    rightArm A p = (hi (region A) + 1 - p).toNat ∧
    (region A).card = (hi (region A) + 1 - lo (region A)).toNat := by
  obtain ⟨I, hI, _⟩ := mem_region.mp (lo_mem he)
  have hp : p ∈ region A := mem_region.mpr ⟨I, hI, h.centre hI⟩
  have hl : (region A).filter (· ≤ p) = Icc (lo (region A)) p := by
    ext x
    rw [mem_filter, mem_Icc]
    exact ⟨fun u => ⟨lo_le u.1, u.2⟩, fun u => ⟨h.between (lo_mem he) hp u.1 u.2, u.2⟩⟩
  have hr : (region A).filter (p ≤ ·) = Icc p (hi (region A)) := by
    ext x
    rw [mem_filter, mem_Icc]
    exact ⟨fun u => ⟨u.2, le_hi u.1⟩,
      fun u => ⟨h.between hp (hi_mem he) u.1 u.2, u.1⟩⟩
  have hu : region A = Icc (lo (region A)) (hi (region A)) := by
    ext x
    rw [mem_Icc]
    exact ⟨fun u => ⟨lo_le u, le_hi u⟩, fun u => h.between (lo_mem he) (hi_mem he) u.1 u.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [leftArm, hl, Int.card_Icc]
  · rw [rightArm, hr, Int.card_Icc]
  exact (congrArg card hu).trans (Int.card_Icc ..)

theorem arm_sum (h : Atlas n A p) (he : (region A).Nonempty) :
    leftArm A p + rightArm A p = (region A).card + 1 := by
  obtain ⟨I, hi, _⟩ := mem_region.mp (lo_mem he)
  have hp : p ∈ region A := mem_region.mpr ⟨I, hi, h.centre hi⟩
  have hl := lo_le hp
  have hr := le_hi hp
  obtain ⟨hl', hr', hw⟩ := arms h he
  omega

def imbalance (A : Family) (p : ℤ) : ℕ :=
  if (region A).Nonempty then
    (leftArm A p - rightArm A p) + (rightArm A p - leftArm A p)
  else 1

private theorem arm_square (l r : ℕ) :
    (l+r)^2 = ((l-r)+(r-l))^2 + 4*(l*r) := by
  rcases le_total l r with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (Nat.le_add_right l d), Nat.add_sub_cancel_left]
    ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.sub_eq_zero_of_le (Nat.le_add_right r d), Nat.add_sub_cancel_left]
  ring

private theorem outer_square {o w t : ℕ} (hs : o + w = t) :
    t^2 = o * (2*t-o) + w^2 := by
  subst t
  rw [show 2*(o+w)-o = o+2*w by omega]
  ring

/-- Exact identity (lg:geometry), including the convention a = 1 when
the ordinary union is empty. The ordinary deficit is the kernel's deficit. -/
theorem geometry (h : Atlas n A p) :
    deficit n A = (n - (region A).card) * (2*n+2 - (n - (region A).card)) +
      (imbalance A p)^2 + 4*((Holes.holes A).card + (absent A p).card) := by
  have hw : ((region A).card + 1)^2 =
      (imbalance A p)^2 + 4*(leftArm A p * rightArm A p) := by
    by_cases he : (region A).Nonempty
    · rw [imbalance, ite_eq_left he, ← arm_sum h he]
      exact arm_square _ _
    rw [imbalance, ite_eq_right he, leftArm, rightArm, not_nonempty_iff_eq_empty.mp he]
    simp
  rw [← rectangle h] at hw
  have hs := outer_square (show (n - (region A).card) + ((region A).card + 1) = n+1 by
    have := h.size
    omega)
  rw [show 2*(n+1) = 2*n+2 by omega] at hs
  have hd := h.eq
  omega

/-- If fewer than (j+2 choose 2) cells are uncovered, one of the intervals
formed by cutting at most j positions off the two ends is covered.
Encode left and right cuts as u and j+1-v with 0 ≤ u < v ≤ j+1. -/
theorem cut_of_choose (h : Atlas n A p)
    (hsize : j < (region A).card)
    (hcuts : (Holes.holes A).card < (j+2).choose 2) :
    ∃ I ∈ A, n - I.card ≤ n - (region A).card + j := by
  have he : (region A).Nonempty := card_pos.mp (by omega)
  obtain ⟨hl, hr, hw⟩ := arms h he
  let D : Block := Icc 0 ((j : ℤ) + 1)
  let f : Pair → Pair := fun r =>
    (lo (region A) + r.1, hi (region A) - ((j : ℤ) + 1 - r.2))
  have hd : D.card = j + 2 := by
    rw [show D = Icc 0 ((j : ℤ) + 1) from rfl, Int.card_Icc]
    omega
  by_contra none
  apply hcuts.not_ge
  rw [← hd, ← card_pairs]
  apply count_inj f
  · intro r hq
    obtain ⟨hu, hv, huv⟩ := mem_pairs.mp hq
    obtain ⟨hu₀, hu₁⟩ := mem_Icc.mp hu
    obtain ⟨hv₀, hv₁⟩ := mem_Icc.mp hv
    have hx : lo (region A) ≤ (f r).1 := by dsimp [f]; omega
    have hy : (f r).2 ≤ hi (region A) := by dsimp [f]; omega
    have hxy : (f r).1 ≤ (f r).2 := by dsimp [f]; omega
    refine Holes.mem_holes.mpr ⟨h.between (lo_mem he) (hi_mem he) hx (hxy.trans hy),
      h.between (lo_mem he) (hi_mem he) (hx.trans hxy) hy, hxy, ?_⟩
    intro I hi hi₁ hi₂
    apply none
    refine ⟨I, hi, ?_⟩
    have hsub : Icc (f r).1 (f r).2 ⊆ I := by
      intro x hmem
      exact segment (h.line hi) hi₁ hi₂ (mem_Icc.mp hmem).1 (mem_Icc.mp hmem).2
    have hib := card_le_card hsub
    rw [Int.card_Icc] at hib
    dsimp [f] at hib
    omega
  intro u _ v _ huv
  have h₁ := congrArg Prod.fst huv
  have h₂ := congrArg Prod.snd huv
  dsimp [f] at h₁ h₂
  apply Prod.ext <;> omega

theorem cuts_gt (z : ℕ) : z < (Nat.sqrt (2*z) + 2).choose 2 := by
  let j := Nat.sqrt (2*z)
  have h₁ : 2*z < (j+1)*(j+1) := Nat.lt_succ_sqrt (2*z)
  have h₂ := pairs_card (Icc (0 : ℤ) ((j : ℤ) + 1))
  rw [card_pairs, Int.card_Icc, show ((j : ℤ) + 1 + 1 - 0).toNat = j+2 by omega] at h₂
  change z < (j+2).choose 2
  nlinarith only [h₁, h₂]

/-- First consequence of (lg:geometry). This gives an actual member with
at most o + floor(sqrt(2z)) omissions on the whole board. -/
theorem cut_from_ends (h : Atlas n A p)
    (hj : Nat.sqrt (2*(Holes.holes A).card) < min (leftArm A p) (rightArm A p)) :
    ∃ I ∈ A, n - I.card ≤ n - (region A).card + Nat.sqrt (2*(Holes.holes A).card) := by
  have hle : leftArm A p ≤ (region A).card := card_le_card (filter_subset ..)
  exact cut_of_choose h (lt_of_lt_of_le ((lt_min_iff.mp hj).1) hle) (cuts_gt _)

end
end Conjectures.Erdos272.Middle.IntervalCells
