module

public import LeanNext.CoverGraph
public import LeanNext.ReducedPairs

/-!
paper/tex/pairs.tex, proof of Proposition prop:pairs-pre, lines 567–615.
The edges here are actual two-point members. We distinguish the case
in which a smallest avoider of the worst point is itself an edge.
The classification is valid without any numerical range restriction.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PairShape
open Finset WorstPoint
open scoped Classical
noncomputable section

variable {n : ℕ} {F : Family} {S B : Block} {a b c x y z : ℤ}

structure Triangle (F : Family) (n : ℕ) (x y z : ℤ) : Prop where
  x_mem : x ∈ board n
  y_mem : y ∈ board n
  z_mem : z ∈ board n
  lt_xy : x < y
  lt_yz : y < z
  xy : ({x,y} : Block) ∈ F
  xz : ({x,z} : Block) ∈ F
  yz : ({y,z} : Block) ∈ F
  cover : ∀ S ∈ F, (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S)

private theorem small_eq (hs : S.card ≤ 2) (ha : a ∈ S) (hb : b ∈ S) (hn : a ≠ b) :
    S = {a,b} :=
  (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    (by simpa [hn] using hs)).symm

/-- There is no fourth edge, including one using an outside vertex. -/
theorem Triangle.exact (t : Triangle F n x y z) :
    tiny F = {({x,y} : Block), {x,z}, {y,z}} := by
  ext S
  simp only [mem_tiny, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hs, h2⟩
    rcases t.cover S hs with h | h | h
    · exact .inl (small_eq h2 h.1 h.2 t.lt_xy.ne)
    · exact .inr (.inl (small_eq h2 h.1 h.2 (t.lt_xy.trans t.lt_yz).ne))
    exact .inr (.inr (small_eq h2 h.1 h.2 t.lt_yz.ne))
  rintro (rfl | rfl | rfl)
  · exact ⟨t.xy, by simp [t.lt_xy.ne]⟩
  · exact ⟨t.xz, by simp [(t.lt_xy.trans t.lt_yz).ne]⟩
  exact ⟨t.yz, by simp [t.lt_yz.ne]⟩

private def edge (F : Family) (x y : ℤ) := x ≠ y ∧ ({x,y} : Block) ∈ F

private theorem hit (w : Witness F n c B) (hs : S ∈ F)
    (he : ({x,y} : Block) ∈ F) : x ∈ S ∨ y ∈ S := by
  obtain ⟨a, ha, ha'⟩ := w.good.hits hs he (w.good.ne w.many hs)
  rw [mem_insert, mem_singleton] at ha'
  rcases ha' with rfl | rfl
  · exact .inl ha
  exact .inr ha

theorem of_three (w : Witness F n c B) (lt_xy : x < y) (lt_yz : y < z)
    (xy : ({x,y} : Block) ∈ F) (xz : ({x,z} : Block) ∈ F)
    (yz : ({y,z} : Block) ∈ F) : Triangle F n x y z := by
  refine ⟨w.inside xy (by simp), w.inside xy (by simp), w.inside xz (by simp),
    lt_xy, lt_yz, xy, xz, yz, ?_⟩
  intro S hs
  have h1 := hit w hs xy
  have h2 := hit w hs xz
  have h3 := hit w hs yz
  tauto

private theorem order_third (w : Witness F n c B)
    (g : CoverGraph.Graph (board n) (edge F)) (hxy : x < y)
    (xy : edge F x y) (xz : edge F x z) (yz : edge F y z) :
    ∃ i j k, Triangle F n i j k := by
  rcases lt_or_gt_of_ne (g.ne xz) with hxz | hzx
  · rcases lt_or_gt_of_ne (g.ne yz) with hyz | hzy
    · exact ⟨x, y, z, of_three w hxy hyz xy.2 xz.2 yz.2⟩
    exact ⟨x, z, y, of_three w hxz hzy xz.2 xy.2 (g.flip yz).2⟩
  exact ⟨z, x, y, of_three w hzx hxy (g.flip xz).2 (g.flip yz).2 xy.2⟩

/-- If a pair avoids c, maximality supplies a pair avoiding every
vertex. The graph reduction then forces a triangle. This branch does
not require an extra assumption on the number of two-point members. -/
theorem triangle_of_avoider (w : Witness F n c B) (hs : S ∈ avoids F c)
    (h2 : S.card ≤ 2) : ∃ x y z, Triangle F n x y z := by
  have short := (w.lower S hs).trans h2
  have g : CoverGraph.Graph (board n) (edge F) := by
    refine ⟨?_, fun h => h.1, ?_, ?_⟩
    · intro a b h
      exact ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩
    · intro a b h
      exact w.inside h.2 (by simp)
    intro a
    obtain ⟨T, ht, na, hT⟩ := w.others a
    obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp (TwoPairs.row_two_le w ht)
    have eq := small_eq (hT.trans short) hu hv ne
    refine ⟨u, v, ⟨ne, eq ▸ ht⟩, ?_, ?_⟩
    · exact fun e => na (e.symm ▸ hu)
    exact fun e => na (e.symm ▸ hv)
  rcases g.classify with sep | tri
  · obtain ⟨i,j,k,l,ij,kl,ik,il,jk,jl⟩ := sep
    have h := hit w ij.2 kl.2
    simp only [mem_insert, mem_singleton] at h
    omega
  obtain ⟨i,j,k,ij,ik,jk,_⟩ := tri
  rcases lt_or_gt_of_ne ij.1 with hij | hji
  · exact order_third w g hij ij ik jk
  exact order_third w g hji (g.flip ij) jk ik

/-- The actual leaves of the pair star. A position common to all
avoiders need not be a leaf. -/
def rays (F : Family) (n : ℕ) (c : ℤ) : Block :=
  ((board n).erase c).filter fun x => ({c,x} : Block) ∈ F

theorem rays_available (w : Witness F n c B) : rays F n c ⊆ available F c n := by
  intro x hx
  obtain ⟨hx, hp⟩ := mem_filter.mp hx
  refine mem_available.mpr ⟨(mem_erase.mp hx).2, ?_⟩
  intro T ht
  obtain ⟨ht, hn⟩ := mem_avoids.mp ht
  exact (hit w ht hp).resolve_left hn

theorem ray_image (w : Witness F n c B) :
    tiny (through F c) = (rays F n c).image (fun x => ({c,x} : Block)) := by
  ext S
  constructor
  · intro hs
    obtain ⟨hT, h2⟩ := mem_tiny.mp hs
    obtain ⟨hs, hc⟩ := mem_through.mp hT
    obtain ⟨x, hx, eq⟩ := tiny_shape hc h2
    have ne : x ≠ c := by
      intro he
      have h := TwoPairs.row_two_le w hs
      rw [eq, he] at h
      simp at h
    exact mem_image.mpr ⟨x, mem_filter.mpr
      ⟨mem_erase.mpr ⟨ne, w.inside hs hx⟩, eq ▸ hs⟩, eq.symm⟩
  intro hs
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
  obtain ⟨hx, hp⟩ := mem_filter.mp hx
  exact mem_tiny.mpr ⟨mem_through.mpr ⟨hp, by simp⟩, by simp [(mem_erase.mp hx).1.symm]⟩

theorem rays_card (w : Witness F n c B) :
    (rays F n c).card = (tiny (through F c)).card := by
  have inj : Function.Injective (fun x : ℤ => ({c,x} : Block)) := by
    intro x y h
    change ({c,x} : Block) = {c,y} at h
    have hx : x ∈ ({c,y} : Block) := by rw [← h]; simp
    have hy : y ∈ ({c,x} : Block) := by rw [h]; simp
    simp only [mem_insert, mem_singleton] at hx hy
    omega
  rw [ray_image w, card_image_of_injective _ inj]

/-- Incidence data at the worst point, in the form needed for the
regular-grid comparison. The variable B is the chosen minimum avoider. -/
structure PairStar (F : Family) (n : ℕ) (c : ℤ) (B : Block) : Prop where
  high : 3 ≤ B.card
  centered : Star (tiny F) c
  unique : ∀ a, Star (tiny F) a → a = c
  through_eq : tiny F = tiny (through F c)
  many : 2 ≤ (tiny (through F c)).card
  leaves : 2 ≤ (rays F n c).card
  forced : ∀ T ∈ avoids F c, rays F n c ⊆ T
  fit : (tiny (through F c)).card ≤ B.card

theorem star_of_high (w : Witness F n c B) (many : 2 ≤ (tiny F).card)
    (high : 3 ≤ B.card) : PairStar F n c B := by
  have centered : Star (tiny F) c := by
    intro T ht
    obtain ⟨ht, h2⟩ := mem_tiny.mp ht
    by_contra hn
    have := w.lower T (mem_avoids.mpr ⟨ht, hn⟩)
    omega
  have eq : tiny F = tiny (through F c) := by
    ext T
    constructor
    · intro ht
      obtain ⟨hf, h2⟩ := mem_tiny.mp ht
      exact mem_tiny.mpr ⟨mem_through.mpr ⟨hf, centered ht⟩, h2⟩
    · intro ht
      obtain ⟨hf, h2⟩ := mem_tiny.mp ht
      exact mem_tiny.mpr ⟨(mem_through.mp hf).1, h2⟩
  have forced (T : Block) (ht : T ∈ avoids F c) : rays F n c ⊆ T :=
    fun _ hx => (mem_available.mp (rays_available w hx)).2 T ht
  have count : 2 ≤ (tiny (through F c)).card := by rwa [← eq]
  refine ⟨high, centered, ?_, eq, count, by rw [rays_card w]; exact count,
    forced, by rw [← rays_card w]; exact card_le_card (forced B w.misses)⟩
  intro a ha
  by_contra ne
  have sub : tiny F ⊆ ({({a,c} : Block)} : Family) := by
    intro T ht
    exact mem_singleton.mpr (small_eq (mem_tiny.mp ht).2 (ha ht) (centered ht) ne)
  have h := card_le_card sub
  rw [card_singleton] at h
  omega

theorem classify (w : Witness F n c B) (many : 2 ≤ (tiny F).card) :
    (∃ x y z, Triangle F n x y z) ∨ PairStar F n c B := by
  rcases le_or_gt B.card 2 with h | h
  · exact .inl (triangle_of_avoider w w.misses h)
  exact .inr (star_of_high w many h)

/-- Extra geometric restrictions on the actual rays in a counterexample.
The σ = 1 incidence estimate and the avoidance cutoff apply before any
choice of flag or board orientation. -/
theorem PairStar.geometry (s : PairStar F n c B) (w : Witness F n c B)
    (big : szabo n < F.card) :
    4 * B.card < 3 * n ∧
    (∀ a ∈ rays F n c, ∀ b ∈ rays F n c, a < b → a + 2 ≤ b) ∧
    2 * (tiny (through F c)).card ≤ n + 1 ∧
    (tiny (through F c)).card + (crooked (avoids F c)).card + 1 ≤ n := by
  have avail := s.leaves.trans (card_le_card (rays_available w))
  obtain ⟨line, step2⟩ := ReducedPairs.common_grid w.good w.inside w.point big avail
  obtain ⟨width, cost⟩ := ReducedPairs.rooted_pairs w.good w.inside w.point big s.many
  refine ⟨?_, ?_, width, by have := mem_board.mp w.point; omega⟩
  · by_contra! large
    apply big.not_ge
    change F.card ≤ n.choose 2 + 1 + (n-1)/4
    apply PairRay.three_quarters w.good w.inside w.point
    intro T ht
    exact large.trans (Nat.mul_le_mul_left 4 (w.lower T ht))
  intro a ha b hb hab
  have := line.line.sep (rays_available w ha) (rays_available w hb) hab
  omega

end
end Conjectures.Erdos272.Middle.PairShape
