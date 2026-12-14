module

public import LeanNext.PairWindow

/-!
The optional common pivot P₀ from pairs.tex 503–511. One regular row
attains its largest start. Its offset works simultaneously in the
corrected single-step estimates on every aligned grid, including the
through reach on steps without a regular avoider.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PairPivot
open Finset ReserveGrid PairWindow
open scoped Classical
noncomputable section

variable {n m d u l r : ℕ} {c P α p q β x : ℤ} {F : Family} {e : Pair}

/-- The common offset is realized by a regular avoiding row. -/
structure Chosen (F : Family) (n m : ℕ) (c P : ℤ) : Prop where
  pos : 1 ≤ P
  top : P ≤ (n : ℤ) - c - m + 1
  attained : ∃ S ∈ avoids (regular F) c, lo S = c + P
  common : Pivot (regular F) (c + P)

theorem choose_pivot (hf : Good F) (hb : Inside n F)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hr : Right F c)
    (ha : Aligned F c d) (hne : (visitors F c d).Nonempty) :
    ∃ P, Chosen F n m c P := by
  obtain ⟨U, hu⟩ := hne
  obtain ⟨hsu, hcu⟩ := mem_avoids.mp hu
  obtain ⟨hreg, hdu⟩ := mem_byStep.mp hsu
  have hright := hr U hreg (by rw [hdu]; exact ha U hsu) hcu
  obtain ⟨S, hs, hcommon⟩ := (hf.sub (regular_sub F)).pivot
    ⟨U, hreg⟩ (fun _ h => (mem_regular.mp h).2.1.ne)
  have hpos : c < lo S := hright.trans_le (hcommon hreg).1
  have hcs : c ∉ S := fun hc => hpos.not_ge (lo_le hc)
  obtain ⟨hsf, hap, hsize⟩ := mem_regular.mp hs
  have hmin := hm S (mem_avoids.mpr ⟨hsf, hcs⟩)
  have hmax := (hap.line.bounds (hb hsf)).2.1
  have hw := hap.line.width
  have hd := hap.line.pos
  have hw' := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ step S by omega)
    (show (0 : ℤ) ≤ (S.card : ℤ) - 1 by omega)
  rw [mul_one] at hw'
  refine ⟨lo S - c, by omega, by omega,
    ⟨S, mem_avoids.mpr ⟨hs, hcs⟩, by omega⟩, ?_⟩
  rw [show c + (lo S - c) = lo S by omega]
  exact hcommon

/-- A real offset P in the original coordinates prescribes the first
index at or beyond that offset in the step-d grid. -/
def reach (P : ℤ) (d : ℕ) : ℤ := -((-P) / (d : ℤ))

theorem below_floor (hd : 0 < d) : x ≤ P / (d : ℤ) ↔ (d : ℤ) * x ≤ P := by
  have hd' : (0 : ℤ) < d := by omega
  have hh := Int.emod_add_mul_ediv P (d : ℤ)
  have hlo := Int.emod_nonneg P hd'.ne'
  have hhi := Int.emod_lt_of_pos P hd'
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h hd'.le
    omega
  intro h
  by_contra! hn
  have hmul := mul_le_mul_of_nonneg_left
    (show P / (d : ℤ) + 1 ≤ x by omega) hd'.le
  rw [mul_add, mul_one] at hmul
  omega

theorem reach_le (hd : 0 < d) : reach P d ≤ x ↔ P ≤ (d : ℤ) * x := by
  have h := below_floor (P := -P) (x := -x) hd
  rw [mul_neg] at h
  unfold reach
  omega

theorem floor_le_reach (P : ℤ) (hd : 0 < d) : P / (d : ℤ) ≤ reach P d := by
  have h1 := (below_floor (P := P) hd).mp le_rfl
  have h2 := (reach_le (P := P) hd).mp le_rfl
  by_contra! h
  exact (mul_lt_mul_of_pos_left h (show (0 : ℤ) < d by omega)).not_ge (h1.trans h2)

theorem reach_pos (hp : 1 ≤ P) (hd : 0 < d) : 1 ≤ reach P d := by
  have h := reach_le (P := P) (x := 0) hd
  rw [mul_zero] at h
  omega

/-- This reach holds even on steps which have no visiting row. -/
theorem root_reach (hp : Pivot (regular F) (c + P)) (d : ℕ) :
    ∀ e ∈ cells (roots F c d) c d, reach P d ≤ e.2 := by
  intro e he
  obtain ⟨S, hs, rfl⟩ := mem_image.mp he
  obtain ⟨ht, hc⟩ := mem_through.mp hs
  have L := byStep_line (F := F) Subset.rfl ht
  have h := (hp (byStep_sub _ d ht)).2
  rw [← L.pix_hi hc, pix] at h
  exact (reach_le L.pos).mpr (by omega)

theorem visitor_limits (hp : Pivot (regular F) (c + P)) (ha : Aligned F c d)
    (he : e ∈ cells (visitors F c d) c d) :
    e.1 ≤ P / (d : ℤ) ∧ reach P d ≤ e.2 := by
  obtain ⟨S, hs, rfl⟩ := mem_image.mp he
  have ht := visitors_sub F c d hs
  have L := byStep_line (F := F) Subset.rfl ht
  obtain ⟨h1, h2⟩ := hp (byStep_sub _ d ht)
  have ep := (ha S ht).endpoints L
  rw [← ep.1, pix] at h1
  rw [← ep.2, pix] at h2
  exact ⟨(below_floor L.pos).mpr (by omega), (reach_le L.pos).mpr (by omega)⟩

theorem window_limits (hp : Pivot (regular F) (c + P)) (ha : Aligned F c d)
    (hw : ReserveGrid.Window (cells (visitors F c d) c d) α p q β) :
    p ≤ P / (d : ℤ) ∧ reach P d ≤ q := by
  obtain ⟨a, ha', hpa⟩ := hw.start
  obtain ⟨b, hb', hqb⟩ := hw.finish
  rw [← hpa, ← hqb]
  exact ⟨(visitor_limits hp ha ha').1, (visitor_limits hp ha hb').2⟩

/-- All pivot constraints and the corrected contribution of one step,
in the notation of (eq:pairs-window). -/
def Priced (F : Family) (n m d u : ℕ) (c P : ℤ) (B : Finset ℕ) : Prop :=
  ∃ α p q β l r,
    ReserveGrid.Window (cells (visitors F c d) c d) α p q β ∧
    (Grid (cells (roots F c d) c d) l r ∨
      (cells (roots F c d) c d = ∅ ∧ l = 0 ∧ r = 0)) ∧
    Feasible m (rightLimit n c d) α p q (max β (r : ℤ)) (reach P d) ∧
    p ≤ P / (d : ℤ) ∧ (m : ℤ) ≤ q ∧ (m : ℤ) ≤ (rightLimit n c d : ℤ) - p + 1 ∧
    contribution F c u d B α p q β l r ≤
      corrected u m d (leftLimit c d) B α p q (max β (r : ℤ)) (reach P d)

theorem priced (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hr : Right F c)
    (hp : Chosen F n m c P) (hd : 0 < d) (ha : Aligned F c d)
    (hne : (visitors F c d).Nonempty) (hu : 100 ≤ u) (B : Finset ℕ) :
    Priced F n m d u c P B := by
  obtain ⟨α, p, q, β, hw⟩ := ha.window hf hr hne
  obtain ⟨l, r, hv, _⟩ := root_bounds hb hc d
  obtain ⟨hl, hr'⟩ := root_limits hb hd hv
  obtain ⟨h1, h2⟩ := window_limits hp.common ha hw
  have h3 := h1.trans (floor_le_reach P hd)
  have h := feasible hb hd ha hw hm h3 h2 hr'
  refine ⟨α, p, q, β, l, r, hw, hv, h, h1, ?_, ?_,
    window_bound hf hb hc hd ha hw hm hu hv (root_reach hp.common d)
      (reach_pos hp.pos hd) hl B⟩
  · have := h.pos
    have := h.firstSize
    omega
  have := h.lastSize
  have := h.bound
  omega

/-- A single offset works across steps and is independent of the
weights or the list of blocked divisors. -/
theorem simultaneous (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hr : Right F c)
    (hex : ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty) :
    ∃ P, Chosen F n m c P ∧
      (∀ d, ∀ e ∈ cells (roots F c d) c d, reach P d ≤ e.2) ∧
      ∀ d, 0 < d → Aligned F c d → (visitors F c d).Nonempty →
      ∀ u, 100 ≤ u → ∀ B, Priced F n m d u c P B := by
  obtain ⟨d, ha, hne⟩ := hex
  obtain ⟨P, hp⟩ := choose_pivot hf hb hm hr ha hne
  exact ⟨P, hp, root_reach hp.common,
    fun _ hd ha' hne' _ hu B => priced hf hb hc hm hr hp hd ha' hne' hu B⟩

end
end Conjectures.Erdos272.Middle.PairPivot
