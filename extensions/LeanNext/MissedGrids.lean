module

public import Lean272.LowLoss

/-!
From actual progressions on the integer board to the common-block count in
low80.tex, §A.2, Lemma lg:low-loss, and paper/guide/tex/middle.tex, Lemma middle:loss.
LowLoss supplies the abstract nearest-hit and triangular counting arguments.
Here the common residue, exact common block, distinct missed intervals and
two compulsory hits with a forbidden interval are derived from admissibility.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.MissedGrids

open Finset LowLoss
open scoped Classical
noncomputable section

variable {a x : ℤ} {n d ℓ u j v i k : ℕ}
variable {A M F : Family} {S T : Block} {C : Finset Cell} {p q : Cell}

def point (a : ℤ) (d i : ℕ) : ℤ := a + i * (d : ℤ)

theorem point_strict (a : ℤ) (hd : 0 < d) : StrictMono (point a d) := by
  intro i k hik
  unfold point
  have := mul_lt_mul_of_pos_right (show (i : ℤ) < k by omega) (show (0 : ℤ) < d by omega)
  omega

/-- Half-open interval in grid coordinates, viewed on the original board. -/
def segment (a : ℤ) (d i k : ℕ) : Block := (Ico i k).image (point a d)

theorem mem_segment :
    x ∈ segment a d i k ↔ ∃ z : ℕ, (i ≤ z ∧ z < k) ∧ point a d z = x := by
  simp only [segment, mem_image, mem_Ico]

theorem point_segment (hd : 0 < d) {z : ℕ} :
    point a d z ∈ segment a d i k ↔ i ≤ z ∧ z < k := by
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := mem_segment.mp h
    exact (point_strict a hd).injective he ▸ ht
  · exact fun h => mem_segment.mpr ⟨z,h,rfl⟩

theorem segment_card (a : ℤ) (hd : 0 < d) (i k : ℕ) :
    (segment a d i k).card = k - i := by
  rw [segment, card_image_of_injective _ (point_strict a hd).injective, Nat.card_Ico]

private def index (a : ℤ) (d : ℕ) (x : ℤ) :=
  if h : ∃ z, point a d z = x then h.choose else 0

private theorem at_index (hd : 0 < d) (hl : a ≤ x) (hv : (d : ℤ) ∣ x - a) :
    point a d (index a d x) = x := by
  have h : ∃ z, point a d z = x := by
    obtain ⟨m,hm⟩ := hv
    have hpos : (0 : ℤ) < d := by omega
    have hm' : 0 ≤ m := nonneg_of_mul_nonneg_right (by omega : 0 ≤ (d : ℤ) * m) hpos
    refine ⟨m.toNat, ?_⟩
    rw [point, Int.toNat_of_nonneg hm', mul_comm m]
    omega
  rw [index, dite_eq_left h]
  exact h.choose_spec

private theorem encode (hs : Line S d) (hl : point a d i = lo S) :
    S = segment a d i (i + S.card) := by
  obtain ⟨m,_,he⟩ := hs.exact
  have hc : S.card = m+1 := by rw [he, seqAP_card _ hs.pos]
  have shift (z : ℕ) : point a d (i+z) = lo S + z * (d : ℤ) := by
    rw [← hl]
    unfold point
    push_cast
    ring
  rw [hc]
  ext x
  rw [he, mem_seqAP, mem_segment]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨i+z, ⟨by omega, by omega⟩, shift z⟩
  · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
    refine ⟨z-i, by omega, ?_⟩
    rw [← shift, Nat.add_sub_of_le hz]

/-- The interval extended by p.1 cells to the left of the common block
and p.2 cells to its right. -/
def interval (a : ℤ) (d u j : ℕ) (p : Cell) : Block :=
  segment a d (u-p.1) (u+j+p.2)

theorem point_interval (hd : 0 < d) {z : ℕ} :
    point a d z ∈ interval a d u j p ↔ covers u j p z := by
  rw [interval, point_segment hd]
  unfold covers
  omega

theorem interval_card (a : ℤ) (hd : 0 < d) (j : ℕ) (h : p.1 ≤ u) :
    (interval a d u j p).card = j + diag p := by
  rw [interval, segment_card a hd]
  unfold LowLoss.diag
  omega

theorem interval_inj (hd : 0 < d) (hj : 1 ≤ j) (hp : p.1 ≤ u) (hq : q.1 ≤ u)
    (eq : interval a d u j p = interval a d u j q) : p = q := by
  have h₁ : point a d (u-p.1) ∈ interval a d u j q := by
    rw [← eq, point_interval hd]
    unfold covers
    omega
  have h₂ : point a d (u-q.1) ∈ interval a d u j p := by
    rw [eq, point_interval hd]
    unfold covers
    omega
  rw [point_interval hd] at h₁ h₂
  unfold covers at h₁ h₂
  have hc := congrArg Finset.card eq
  rw [interval_card a hd j hp, interval_card a hd j hq] at hc
  unfold LowLoss.diag at hc
  exact Prod.ext (by omega) (by omega)

/-- A representation of a family of board progressions. We only need
the part of the grid between the outermost endpoints in the family. -/
structure Layout (n d ℓ : ℕ) (A : Family) (a : ℤ) (u j v : ℕ) (C : Finset Cell) : Prop where
  pos : 0 < d
  common : 1 ≤ j
  room : u+j+v ≤ 1+(n-1)/d
  inside : ∀ z < u+j+v, point a d z ∈ board n
  shape : Step u j v ℓ C
  rows : A = C.image (interval a d u j)

/-- A nonempty subfamily of regular rows of the same step has one
residue, even when it consists of just one row. -/
private theorem common_residue (hf : Good A) (ha : A.Nonempty)
    (hl : ∀ S ∈ A, Line S d) :
    ∃ a : ℤ, (∃ T ∈ A, a ∈ T) ∧
      ∀ S ∈ A, S = segment a d (index a d (lo S)) (index a d (lo S) + S.card) := by
  obtain ⟨T,ht,hmin⟩ := exists_min_image A lo ha
  have ht' := hl T ht
  refine ⟨lo T, ⟨T,ht,lo_mem ht'.ne⟩, ?_⟩
  intro S hs
  have hs' := hl S hs
  apply encode hs'
  apply at_index hs'.pos (hmin S hs)
  by_cases eq : S = T
  · rw [eq, sub_self]
    exact dvd_zero _
  obtain ⟨x,hx,hy⟩ := hf.meets hs ht eq
  have hsum := dvd_add (hs'.divides hx (lo_mem hs'.ne)) (ht'.divides (lo_mem ht'.ne) hy)
  rwa [sub_add_sub_cancel] at hsum

/-- The largest start and the smallest exclusive end overlap. -/
private theorem cross (hf : Good A) (ha : A.Nonempty) (hd : 0 < d)
    (L R : Block → ℕ) (hs : ∀ S ∈ A, L S < R S)
    (he : ∀ S ∈ A, S = segment a d (L S) (R S)) :
    ∃ u t : ℕ, u < t ∧ (∃ S ∈ A, L S = u) ∧ (∃ T ∈ A, R T = t) ∧
      ∀ S ∈ A, L S ≤ u ∧ t ≤ R S := by
  obtain ⟨S,hS,hmax⟩ := exists_max_image A L ha
  obtain ⟨T,hT,hmin⟩ := exists_min_image A R ha
  refine ⟨L S,R T,?_,⟨S,hS,rfl⟩,⟨T,hT,rfl⟩,fun X hx => ⟨hmax X hx,hmin X hx⟩⟩
  by_cases eq : S = T
  · rw [eq]
    exact hs T hT
  obtain ⟨x,hx,hy⟩ := hf.meets hS hT eq
  have hx' : x ∈ segment a d (L S) (R S) := he S hS ▸ hx
  have hy' : x ∈ segment a d (L T) (R T) := he T hT ▸ hy
  obtain ⟨z,hz,rfl⟩ := mem_segment.mp hx'
  exact hz.1.trans_lt ((point_segment hd).mp hy').2

private theorem length_bound {w : ℕ} (hd : 0 < d) (hw : 0 < w)
    (hl : 1 ≤ a) (hr : point a d (w-1) ≤ n) :
    w ≤ 1+(n-1)/d ∧ ∀ z < w, point a d z ∈ board n := by
  have he : (((w-1)*d : ℕ) : ℤ) ≤ (n : ℤ)-1 := by
    rw [Nat.cast_mul]
    unfold point at hr
    omega
  have hdiv := (Nat.le_div_iff_mul_le hd).mpr (show (w-1)*d ≤ n-1 by omega)
  refine ⟨by omega, ?_⟩
  intro z hz
  have l := (point_strict a hd).monotone (Nat.zero_le z)
  have r := (point_strict a hd).monotone (show z ≤ w-1 by omega)
  rw [show point a d 0 = a by simp [point]] at l
  exact mem_board.mpr ⟨hl.trans l, r.trans hr⟩

/-- Construct all the input geometry of LowLoss.Step from actual
regular members. There is no assumption about their common block. -/
theorem layout (hf : Good A) (hb : Inside n A) (ha : A.Nonempty)
    (hl : ∀ S ∈ A, Line S d) (hs : ∀ S ∈ A, ℓ ≤ S.card) :
    ∃ a u j v C, Layout n d ℓ A a u j v C := by
  obtain ⟨a,⟨T,ht,hat⟩,hseg⟩ := common_residue hf ha hl
  have hd := (hl T ht).pos
  let L (S : Block) := index a d (lo S)
  let R (S : Block) := L S + S.card
  have hlen (S : Block) (hS : S ∈ A) : R S = L S + S.card ∧ 0 < S.card :=
    ⟨rfl,card_pos.mpr (hl S hS).ne⟩
  have lt (S : Block) (hS : S ∈ A) : L S < R S := by
    obtain ⟨h₁,h₂⟩ := hlen S hS
    omega
  have he : ∀ S ∈ A, S = segment a d (L S) (R S) := hseg
  obtain ⟨u,t,hu,⟨X,hX,hL⟩,⟨Y,hY,hR⟩,hfit⟩ := cross hf ha hd L R lt he
  obtain ⟨Z,hZ,hmax⟩ := exists_max_image A R ha
  have htz := (hfit Z hZ).2
  have hz := lt Z hZ
  have hlast : point a d (R Z-1) ∈ Z := by
    have hh : point a d (R Z-1) ∈ segment a d (L Z) (R Z) :=
      (point_segment hd).mpr ⟨by omega, by omega⟩
    exact Eq.mpr (congrArg (fun U => point a d (R Z-1) ∈ U) (he Z hZ)) hh
  obtain ⟨hg,hinside⟩ := length_bound (n := n) (w := R Z) hd (by omega)
    (mem_board.mp (hb ht hat)).1 (mem_board.mp (hb hZ hlast)).2
  let f (S : Block) : Cell := (u - L S, R S - t)
  have hsum : u+(t-u)+(R Z-t) = R Z := by omega
  refine ⟨a,u,t-u,R Z-t,A.image f,hd,by omega,by rw [hsum]; exact hg,?_,?_,?_⟩
  · rw [hsum]
    exact hinside
  · constructor
    · intro p hp
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
      obtain ⟨hl',hr'⟩ := hfit S hS
      have hm := hmax S hS
      have hsize := hs S hS
      have hc := (hlen S hS).1
      unfold fitted LowLoss.diag
      dsimp only [f]
      exact ⟨by omega, by omega, by omega⟩
    · exact ⟨f X,mem_image_of_mem f hX,show u-L X = 0 by omega⟩
    · exact ⟨f Y,mem_image_of_mem f hY,show R Y-t = 0 by omega⟩
  · have row (S : Block) (hS : S ∈ A) : interval a d u (t-u) (f S) = S := by
      obtain ⟨hl',hr'⟩ := hfit S hS
      change segment a d (u-(u-L S)) (u+(t-u)+(R S-t)) = S
      rw [show u-(u-L S) = L S by omega, show u+(t-u)+(R S-t) = R S by omega]
      exact (he S hS).symm
    ext S
    constructor
    · intro hS
      exact mem_image.mpr ⟨f S,mem_image_of_mem f hS,row S hS⟩
    · intro hS
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hS
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hp
      rw [row U hU]
      exact hU

/-- Trace on the occupied part of the residue grid, retaining row identity
when different members have the same trace. -/
def trace (a : ℤ) (d w : ℕ) (S : Block) : Finset ℕ :=
  (range w).filter (fun z => point a d z ∈ S)

theorem mem_trace {w z : ℕ} :
    z ∈ trace a d w S ↔ z < w ∧ point a d z ∈ S := by
  simp only [trace,mem_filter,mem_range]

theorem Layout.count (h : Layout n d ℓ A a u j v C) : A.card = C.card := by
  rw [h.rows]
  apply card_image_of_injOn
  intro p hp q hq he
  exact interval_inj h.pos h.common (h.shape.fit p hp).1 (h.shape.fit q hq).1 he

theorem Layout.common_iff (h : Layout n d ℓ A a u j v C) :
    (∀ S ∈ A, x ∈ S) ↔ x ∈ segment a d u (u+j) := by
  constructor
  · intro hall
    obtain ⟨p,hp,hp₀⟩ := h.shape.begins
    obtain ⟨q,hq,hq₀⟩ := h.shape.ends
    rw [h.rows] at hall
    have h₁ := hall _ (mem_image_of_mem (interval a d u j) hp)
    have h₂ := hall _ (mem_image_of_mem (interval a d u j) hq)
    obtain ⟨z,⟨hz,_⟩,rfl⟩ := mem_segment.mp h₁
    have hr := ((point_interval h.pos).mp h₂).2
    exact (point_segment h.pos).mpr ⟨by omega,by omega⟩
  · intro hx S hs
    obtain ⟨z,⟨hz,hz'⟩,rfl⟩ := mem_segment.mp hx
    rw [h.rows] at hs
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    exact (point_interval h.pos).mpr ⟨by omega,by omega⟩

/-- A member of the ambient good family meets every actual grid interval.
No condition is imposed on its off-grid terms. -/
theorem Layout.meets (h : Layout n d ℓ A a u j v C) (hf : Good F)
    (ha : A ⊆ F) (hs : S ∈ F) :
    LowLoss.meets u j C (trace a d (u+j+v) S) := by
  intro p hp
  have hI : interval a d u j p ∈ A := by
    rw [h.rows]
    exact mem_image_of_mem _ hp
  have hne : (interval a d u j p).Nonempty := by
    have := h.common
    exact ⟨point a d u,(point_interval h.pos).mpr ⟨by omega,by omega⟩⟩
  have hit : ∃ x ∈ interval a d u j p, x ∈ S := by
    by_cases eq : interval a d u j p = S
    · obtain ⟨x,hx⟩ := hne
      exact ⟨x,hx,eq ▸ hx⟩
    exact hf.meets (ha hI) hs eq
  obtain ⟨x,hx,hxs⟩ := hit
  obtain ⟨z,⟨_,hz⟩,rfl⟩ := mem_segment.mp hx
  have hv := (h.shape.fit p hp).2.1
  exact ⟨z,mem_trace.mpr ⟨by omega,hxs⟩,(point_interval h.pos).mp hx⟩

theorem Layout.misses_iff (h : Layout n d ℓ A a u j v C) (S : Block) :
    misses u j (trace a d (u+j+v) S) ↔ Disjoint S (segment a d u (u+j)) := by
  constructor
  · intro hm
    apply disjoint_left.mpr
    intro x hx hs
    obtain ⟨z,⟨hl,hr⟩,rfl⟩ := mem_segment.mp hs
    have := hm z (mem_trace.mpr ⟨by omega,hx⟩)
    omega
  · intro hs z hz
    obtain ⟨_,hm⟩ := mem_trace.mp hz
    by_contra! he
    exact disjoint_left.mp hs hm ((point_segment h.pos).mpr ⟨by omega,by omega⟩)

/-- Original board points on either side of a missed corner. -/
def leftHit (a : ℤ) (d u : ℕ) (p : Cell) : ℤ := point a d (u-(p.1+1))
def rightHit (a : ℤ) (d u j : ℕ) (p : Cell) : ℤ := point a d (u+j+p.2)

theorem Layout.hits (h : Layout n d ℓ A a u j v C)
    (hn : Nearest u j v (trace a d (u+j+v) S) p) :
    leftHit a d u p < rightHit a d u j p ∧
    leftHit a d u p ∈ S ∧ rightHit a d u j p ∈ S ∧
    Disjoint S (interval a d u j p) := by
  have hl := hn.left
  have hr := hn.right
  refine ⟨point_strict a h.pos (show u-(p.1+1) < u+j+p.2 by omega),
    (mem_trace.mp hn.leftHit).2,(mem_trace.mp hn.rightHit).2,?_⟩
  apply disjoint_left.mpr
  intro x hx hi
  obtain ⟨z,⟨_,hz⟩,rfl⟩ := mem_segment.mp hi
  exact hn.empty z (mem_trace.mpr ⟨by omega,hx⟩) ((point_interval h.pos).mp hi)

/-- At the fixed label pair, exactly j + diag p sites are removed by
the empty interval. Additional unavailable sites can only help. -/
theorem Layout.available (h : Layout n d ℓ A a u j v C) (hp : p.1 ≤ u) (hq : p.2 ≤ v) :
    (board n \ interval a d u j p).card = n - (j + diag p) := by
  have sub : interval a d u j p ⊆ board n := by
    intro x hx
    obtain ⟨z,⟨_,hz⟩,rfl⟩ := mem_segment.mp hx
    exact h.inside z (by omega)
  rw [card_sdiff_of_subset sub,card_board,interval_card a h.pos j hp]

/-- An actual occupied nearest-hit class. Only rows missing the common
block are considered, and marks identify distances minus one. -/
def classes (M : Family) (a : ℤ) (d u j v : ℕ) : Finset Cell :=
  marks M (trace a d (u+j+v)) u j

theorem Layout.occupied (h : Layout n d ℓ A a u j v C) (hf : Good F)
    (ha : A ⊆ F) (hm : M ⊆ F) (hp : p ∈ classes M a d u j v) :
    p.1 < u ∧ p.2 < v ∧ p ∉ C ∧ interval a d u j p ∉ F ∧
      ∃ S ∈ M, leftHit a d u p ∈ S ∧ rightHit a d u j p ∈ S ∧
        Disjoint S (interval a d u j p) := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
  obtain ⟨hS,hmiss⟩ := mem_filter.mp hs
  have hh := h.meets hf ha (hm hS)
  have hn := mark_nearest h.shape hh hmiss
  obtain ⟨_,hl,hr,hdis⟩ := h.hits hn
  refine ⟨hn.left,hn.right,?_,?_,S,hS,hl,hr,hdis⟩
  · intro hcell
    obtain ⟨z,hz,hcover⟩ := hh _ hcell
    exact hn.empty z hz hcover
  · intro hrow
    have ne := show S ≠ interval a d u j (mark u j (trace a d (u+j+v) S)) from
      fun he => disjoint_left.mp hdis hl (he ▸ hl)
    obtain ⟨x,hx,hy⟩ := hf.meets (hm hS) hrow ne
    exact disjoint_left.mp hdis hx hy

/-- Distinct distance pairs give distinct absent board progressions. -/
theorem Layout.missing_count (h : Layout n d ℓ A a u j v C) (hf : Good F)
    (ha : A ⊆ F) (hm : M ⊆ F) :
    let D := classes M a d u j v
    (D.image (interval a d u j)).card = D.card ∧
      Disjoint F (D.image (interval a d u j)) := by
  dsimp only
  constructor
  · apply card_image_of_injOn
    intro p hp q hq he
    exact interval_inj h.pos h.common (h.occupied hf ha hm hp).1.le
      (h.occupied hf ha hm hq).1.le he
  · apply disjoint_left.mpr
    intro S hs hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact (h.occupied hf ha hm hp).2.2.2.1 hs

/-- Reader's grid loss inequality with the actual number of distinct pairs.
In particular, no list of absent starts is supplied by the caller. -/
theorem Layout.loss (h : Layout n d ℓ A a u j v C) (hf : Good F)
    (ha : A ⊆ F) (hm : M ⊆ F) :
    erosion (1+(n-1)/d) ℓ j + ((classes M a d u j v).card - triangle (ℓ-j))
      ≤ allowance (1+(n-1)/d) ℓ - A.card := by
  rw [h.count]
  apply corner_loss h.common h.room h.shape
  intro p hp
  obtain ⟨hl,hr,hc,_⟩ := h.occupied hf ha hm hp
  exact ⟨hl,hr,hc⟩

/-- Apply the nonordinary step inequality directly to a nonempty family A
of actual progressions of the prescribed step and length threshold. M can
be the measured crooked members or any other subfamily. -/
theorem grid_loss (hf : Good F) (hb : Inside n F) (ha : A ⊆ F) (hm : M ⊆ F)
    (hne : A.Nonempty) (hl : ∀ S ∈ A, Line S d) (hs : ∀ S ∈ A, ℓ ≤ S.card) :
    ∃ a u j v C, Layout n d ℓ A a u j v C ∧
      erosion (1+(n-1)/d) ℓ j + ((classes M a d u j v).card - triangle (ℓ-j))
        ≤ allowance (1+(n-1)/d) ℓ - A.card := by
  obtain ⟨a,u,j,v,C,h⟩ := layout (hf.sub ha) (n := n) (fun _ h => hb (ha h)) hne hl hs
  exact ⟨a,u,j,v,C,h,h.loss hf ha hm⟩

end
end Conjectures.Erdos272.Middle.MissedGrids
