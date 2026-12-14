module

public import LeanNext.ProtectedPairs

/-! paper/tex/pairs.tex, Lemma lem:pairs-one (lines 1335–1363).
The nearest signed offset u serves as a unit. We never divide a row by u
in a field. The integer coordinates are obtained from filled progressions.
The last count also uses the incompatibility in paper/tex/large-tables.tex,
§lg:marks, of the two positive forms at the same signed offset. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SinglePair
open Finset
open scoped Classical
noncomputable section

abbrev unpaid := ProtectedPairs.unpaid
abbrev singles := ProtectedPairs.singles

variable {n r : ℕ} {F G : Family} {S T P : Block} {c u y z a b i j : ℤ}

def Nearest (S : Block) (c u : ℤ) : Prop :=
  ∀ w ∈ S, w ≠ c → u.natAbs ≤ (w - c).natAbs

theorem step_ge (near : Nearest S c u) (sub : P ⊆ S) (h : Line P r)
    (hc : c ∈ P) (hz : z ∈ P) (hn : z ≠ c) : u.natAbs ≤ r := by
  obtain ⟨w, hw, he⟩ := h.neighbour hc hz hn
  have hp := h.pos
  exact (near w (sub hw) (by omega)).trans_eq he

theorem via_nearest (near : Nearest S c u) (hn : a ≠ c)
    (he : (a - c).natAbs = u.natAbs) (sp : Spans S c a z) :
    joins S c z u.natAbs := by
  obtain ⟨P, sub, ⟨r, hl⟩, hc, ha, hz⟩ := sp
  have lower := step_ge near sub hl hc ha hn
  have upper := Nat.le_of_dvd (show 0 < (a - c).natAbs by omega)
    (Int.natCast_dvd.mp (hl.divides hc ha))
  have eq : r = u.natAbs := by omega
  exact ⟨P, sub, eq ▸ hl, hc, hz⟩

/-- Signed coordinates of a point on the run through c. -/
theorem coordinate (h : joins S c z u.natAbs) : ∃ j : ℤ, z = c + u * j := by
  obtain ⟨P, _, hl, hc, hz⟩ := h
  obtain ⟨k, hk⟩ := hl.divides hc hz
  rcases le_total 0 u with hu | hu
  · rw [show (u.natAbs : ℤ) = u by omega] at hk
    exact ⟨k, by omega⟩
  rw [show (u.natAbs : ℤ) = -u by omega, neg_mul] at hk
  exact ⟨-k, by rw [mul_neg]; omega⟩

theorem between (h : joins S c (c + u*j) u.natAbs)
    (hi : (0 ≤ i ∧ i ≤ j) ∨ (j ≤ i ∧ i ≤ 0)) :
    joins S c (c + u*i) u.natAbs := by
  obtain ⟨P, sub, hl, hc, hz⟩ := h
  refine ⟨P, sub, hl, hc, (hl.mem_iff hc).mpr ?_⟩
  have h1 := lo_le hc
  have h2 := le_hi hc
  have h3 := lo_le hz
  have h4 := le_hi hz
  have hm : (0 ≤ u*i ∧ u*i ≤ u*j) ∨ (u*j ≤ u*i ∧ u*i ≤ 0) := by
    rcases hi with ⟨hi, hij⟩ | ⟨hji, hi⟩
    · rcases le_total 0 u with hu | hu
      · exact .inl ⟨mul_nonneg hu hi, mul_le_mul_of_nonneg_left hij hu⟩
      · exact .inr ⟨mul_le_mul_of_nonpos_left hij hu, mul_nonpos_of_nonpos_of_nonneg hu hi⟩
    · rcases le_total 0 u with hu | hu
      · exact .inr ⟨mul_le_mul_of_nonneg_left hji hu, mul_nonpos_of_nonneg_of_nonpos hu hi⟩
      · exact .inl ⟨mul_nonneg_of_nonpos_of_nonpos hu hi, mul_le_mul_of_nonpos_left hji hu⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (dvd_refl u.natAbs)) _

theorem point_mem (h : joins S c z r) : z ∈ S := by
  obtain ⟨_, sub, _, _, hz⟩ := h
  exact sub hz

theorem point_ne (c : ℤ) (hu : u ≠ 0) (h : i ≠ j) : c + u*i ≠ c + u*j :=
  fun e => h (mul_left_cancel₀ hu (add_left_cancel e))

theorem off_root (c : ℤ) (hu : u ≠ 0) (hi : i ≠ 0) : c + u*i ≠ c := by
  simpa using point_ne c hu hi

theorem off_unit (c : ℤ) (hu : u ≠ 0) (hi : i ≠ 1) : c + u*i ≠ c + u := by
  simpa using point_ne c hu hi

structure Lone (S : Block) (c u y : ℤ) : Prop where
  root : c ∈ S
  unit_mem : c + u ∈ S
  unit_ne : u ≠ 0
  near : Nearest S c u
  tail_mem : y ∈ S
  last_ne : y ≠ c
  diff : y ≠ c + u
  missing : ¬ joins S c y u.natAbs
  few : (unpaid c S).card ≤ 1
  size : 4 ≤ S.card

theorem choose_lone (hs : S ∈ singles F c) : ∃ u y, Lone S c u y := by
  obtain ⟨hr, size, few⟩ := ProtectedPairs.mem_singles.mp hs
  obtain ⟨hT, bad⟩ := mem_crooked.mp hr
  have hc := (mem_through.mp hT).2
  have he : (S.erase c).Nonempty := by
    rw [← card_pos, card_erase_of_mem hc]
    omega
  obtain ⟨a, ha, hmin⟩ := exists_min_image _ (fun z : ℤ => (z-c).natAbs) he
  obtain ⟨an, ha⟩ := mem_erase.mp ha
  have near : Nearest S c (a-c) :=
    fun z hz zn => hmin z (mem_erase.mpr ⟨zn, hz⟩)
  obtain ⟨y, hy, yn, miss⟩ : ∃ y ∈ S, y ≠ c ∧ ¬ joins S c y (a-c).natAbs := by
    by_contra! hall
    exact bad (line_of_centre (show 0 < (a-c).natAbs by omega) hc hall).ap
  refine ⟨a-c, y, hc, by rw [show c + (a-c) = a by omega]; exact ha, by omega, near, hy, yn, ?_, miss, few, size⟩
  intro eq
  have ya : y = a := by omega
  rw [ya] at miss
  exact miss (via_nearest near an rfl (span_repeat hc ha))

theorem bad_link (ha : a ∈ S) (hb : b ∈ S) (na : a ≠ c) (nb : b ≠ c)
    (ne : a ≠ b) (hn : ¬ Spans S c a b) : tie a b ∈ unpaid c S := by
  rcases lt_or_gt_of_ne ne with h | h
  · rw [tie, min_eq_left h.le, max_eq_right h.le]
    exact ProtectedPairs.mem_unpaid.mpr ⟨mem_links.mpr ⟨ha, hb, na, nb, h⟩, hn⟩
  rw [tie, min_eq_right h.le, max_eq_left h.le]
  exact ProtectedPairs.mem_unpaid.mpr ⟨mem_links.mpr ⟨hb, ha, nb, na, h⟩,
    fun e => hn e.flip⟩

namespace Lone

theorem bad (h : Lone S c u y) : ¬ Spans S c (c+u) y := by
  intro sp
  have hu := h.unit_ne
  exact h.missing (via_nearest h.near (show c+u ≠ c by omega) (by rw [add_sub_cancel_left]) sp)

/-- Any third nonroot point must span with each endpoint of the unpaid pair. -/
theorem span (h : Lone S c u y) (hz : z ∈ S) (nz : z ≠ c)
    (za : z ≠ c + u) (zy : z ≠ y) (hb : b ∈ S) (nb : b ≠ c) :
    Spans S c b z := by
  by_cases bz : b = z
  · subst b
    exact span_repeat h.root hz
  by_contra hn
  have hu := h.unit_ne
  have e := card_le_one.mp h.few _ (bad_link h.unit_mem h.tail_mem (by omega)
    h.last_ne h.diff.symm h.bad) _ (bad_link hb hz nb nz bz hn)
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  change min (c+u) y = min b z at e₁
  change max (c+u) y = max b z at e₂
  omega

theorem fine (h : Lone S c u y) (hz : z ∈ S) (zy : z ≠ y) :
    joins S c z u.natAbs := by
  have hu := h.unit_ne
  apply via_nearest h.near (show c+u ≠ c by omega) (by rw [add_sub_cancel_left])
  by_cases eq : z = c
  · subst z
    exact (span_repeat h.unit_mem h.root).swap
  by_cases za : z = c + u
  · subst z
    exact span_repeat h.root h.unit_mem
  exact h.span hz eq za zy h.unit_mem (by omega)

/-- The opposite nearest term would create a second unspanned pair. -/
theorem no_back (h : Lone S c u y) : c - u ∉ S := by
  intro hz
  have hu := h.unit_ne
  have hn : c - u ≠ c := by omega
  have he : (c - u - c).natAbs = u.natAbs := by omega
  have zy : c - u ≠ y := by
    intro eq
    apply h.missing
    rw [← eq]
    exact via_nearest h.near hn he (span_repeat h.root hz)
  exact h.missing (via_nearest h.near hn he (h.span hz hn (by omega) zy h.tail_mem h.last_ne).flip)

theorem forward (h : Lone S c u y) (hz : z ∈ S) (zy : z ≠ y) :
    ∃ j : ℤ, 0 ≤ j ∧ z = c + u*j := by
  have line := h.fine hz zy
  obtain ⟨j, rfl⟩ := coordinate line
  refine ⟨j, ?_, rfl⟩
  by_contra! hn
  have hm := point_mem (between (i := -1) line (.inr ⟨by omega, by omega⟩))
  exact h.no_back (by simpa [sub_eq_add_neg] using hm)

theorem two (h : Lone S c u y) : c + 2*u ∈ S ∧ c + 2*u ≠ y := by
  obtain ⟨z, hz, hn⟩ : ∃ z ∈ S, z ∉ ({c, c+u, y} : Block) := by
    by_contra! sub
    have hs := card_le_card (show S ⊆ ({c, c+u, y} : Block) from fun _ hz => sub _ hz)
    have small : ({c, c+u, y} : Block).card ≤ 3 :=
      (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
        (Nat.succ_le_succ (card_singleton _).le)))
    have := h.size
    omega
  simp only [mem_insert, mem_singleton, not_or] at hn
  obtain ⟨j, hj, eq⟩ := h.forward hz hn.2.2
  have ge : 2 ≤ j := by
    by_contra! small
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact hn.1 (by simpa using eq)
    · exact hn.2.1 (by simpa using eq)
  have line := h.fine hz hn.2.2
  rw [eq] at line
  have l := between (i := 2) line (.inl ⟨by omega, ge⟩)
  rw [mul_comm u 2] at l
  exact ⟨point_mem l, fun e => h.missing (e ▸ l)⟩

/-- A progression through the exceptional point and another nonunit
point must have step strictly larger than the nearest distance. -/
theorem larger (h : Lone S c u y) (hz : z ∈ S) (nz : z ≠ c)
    (za : z ≠ c + u) (zy : z ≠ y) :
    ∃ r : ℕ, u.natAbs < r ∧ (r : ℤ) ∣ z - c ∧
      (r : ℤ) ∣ y - c ∧ joins S c y r := by
  obtain ⟨P, sub, ⟨r, hl⟩, hc, hy, hz⟩ := h.span hz nz za zy h.tail_mem h.last_ne
  have ge := step_ge h.near sub hl hc hy h.last_ne
  have hj : joins S c y r := ⟨P, sub, hl, hc, hy⟩
  have ne : r ≠ u.natAbs := fun e => h.missing (e ▸ hj)
  exact ⟨r, by omega, hl.divides hc hz, hl.divides hc hy, hj⟩

theorem double_step (h : Lone S c u y) : joins S c y (2*u).natAbs := by
  have hu := h.unit_ne
  obtain ⟨r, hr, div, _, line⟩ := h.larger h.two.1 (by omega) (by omega) h.two.2
  rw [add_sub_cancel_left] at div
  obtain ⟨k, hk⟩ := Int.natCast_dvd.mp div
  have eq : (2*u).natAbs = 2*u.natAbs := by omega
  have k1 : k = 1 := by
    by_cases h0 : k = 0
    · rw [h0, mul_zero] at hk
      omega
    by_contra h1
    have := Nat.mul_le_mul_left r (show 2 ≤ k by omega)
    omega
  rw [k1, mul_one] at hk
  rwa [hk]

/-- Let y = c + 2tu. If t ≥ 4, the run includes the odd index
2 * floor(t/2) - 1. Its gcd with 2t is one. -/
theorem no_long (h : Lone S c u y) {t : ℤ} (eq : y = c + (2*u)*t) (ht : 4 ≤ t) :
    False := by
  let m := t / 2
  have hm : t = 2*m ∨ t = 2*m + 1 := by unfold m; omega
  have hu := h.unit_ne
  have line := h.double_step
  rw [eq] at line
  have prev := point_mem (between (i := t-1) line (.inl ⟨by omega, by omega⟩))
  have ne : c + (2*u)*(t-1) ≠ y := by
    rw [eq]
    exact point_ne c (by omega) (by omega)
  have fineLine := h.fine prev ne
  rw [show 2*u*(t-1) = u*(2*t-2) by ring] at fineLine
  have hz := point_mem (between (i := 2*m-1) fineLine (.inl ⟨by omega, by omega⟩))
  have zy : c + u*(2*m-1) ≠ y := by
    rw [eq, show 2*u*t = u*(2*t) by ring]
    exact point_ne c hu (by omega)
  obtain ⟨r, hr, dz, dy, _⟩ := h.larger hz (off_root c hu (by omega))
    (off_unit c hu (by omega)) zy
  rw [add_sub_cancel_left] at dz
  rw [eq, add_sub_cancel_left] at dy
  have d4 : (r : ℤ) ∣ 4*u := by
    have diff := dvd_sub dy (dvd_mul_of_dvd_right dz (2 : ℤ))
    rcases hm with he | he
    · rw [he] at diff
      convert dvd_mul_of_dvd_right diff (2 : ℤ) using 1
      ring
    · rw [he] at diff
      convert diff using 1
      ring
  have du : (r : ℤ) ∣ u := by
    have dd := dvd_sub (dvd_mul_of_dvd_left dz (2*m-1)) (dvd_mul_of_dvd_left d4 (m*(m-1)))
    convert dd using 1
    ring
  exact hr.not_ge (Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp du))

theorem options (h : Lone S c u y) :
    y = c - 2*u ∨ y = c + 4*u ∨ y = c + 6*u := by
  obtain ⟨t, eq⟩ := coordinate h.double_step
  have hu := h.unit_ne
  have lb : -1 ≤ t := by
    by_contra! ht
    have line := h.double_step
    rw [eq] at line
    have hz := point_mem (between (i := -1) line (.inr ⟨by omega, by omega⟩))
    have ne : c + (2*u)*(-1) ≠ y := by
      rw [eq]
      exact point_ne c (by omega) (by omega)
    obtain ⟨j, hj, he⟩ := h.forward hz ne
    rw [show 2*u*(-1) = u*(-2) by ring] at he
    exact point_ne c hu (show (-2 : ℤ) ≠ j by omega) he
  have ub : t < 4 := lt_of_not_ge (fun ht => h.no_long eq ht)
  have n0 : t ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at eq
    exact h.last_ne eq
  have n1 : t ≠ 1 := by
    intro h1
    rw [h1, mul_one] at eq
    exact h.two.2 eq.symm
  rcases (show t = -1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl
  · left
    rw [eq]
    ring
  · right
    left
    rw [eq]
    ring
  · right
    right
    rw [eq]
    ring

theorem run_of_six (h : Lone S c u y) (he : y = c + 6*u) :
    joins S c (c + u*4) u.natAbs := by
  have l := h.double_step
  rw [he, show 6*u = 2*u*3 by ring] at l
  have hz := point_mem (between (i := 2) l (.inl ⟨by omega, by omega⟩))
  rw [show 2*u*2 = u*4 by ring] at hz
  have := h.unit_ne
  exact h.fine hz (by omega)

/-- When the exceptional point is behind the root, a third forward
step would span with it at a step dividing both 2u and 3u. -/
theorem no_three (h : Lone S c u y) (he : y = c - 2*u) : c + u*3 ∉ S := by
  intro hz
  have hu := h.unit_ne
  obtain ⟨r, hr, dz, dy, _⟩ := h.larger hz (by omega) (by omega) (by omega)
  rw [he] at dy
  have du : (r : ℤ) ∣ u := by
    convert dvd_add dz dy using 1
    ring
  exact hr.not_ge (Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp du))

/-- The three possibilities of the one-pair lemma, in board coordinates. -/
theorem shapes (h : Lone S c u y) :
    S = {c, c+u, c+2*u, c-2*u} ∨ S = {c, c+u, c+2*u, c+4*u} ∨
    S = {c, c+u, c+2*u, c+3*u, c+4*u, c+6*u} := by
  have basic : ({c, c+u, c+2*u, y} : Block) ⊆ S :=
    insert_subset h.root (insert_subset h.unit_mem
      (insert_subset h.two.1 (singleton_subset_iff.mpr h.tail_mem)))
  have run (z : ℤ) (hz : z ∈ S) (zy : z ≠ y) :
      ∃ j : ℤ, 0 ≤ j ∧ z = c + u*j ∧ joins S c (c + u*j) u.natAbs := by
    obtain ⟨j, hj, he⟩ := h.forward hz zy
    exact ⟨j, hj, he, by rw [← he]; exact h.fine hz zy⟩
  rcases h.options with he | he | he
  · left
    refine Subset.antisymm ?_ ?_
    swap
    · rw [← he]
      exact basic
    intro z hz
    simp only [mem_insert, mem_singleton]
    by_cases zy : z = y
    · omega
    obtain ⟨j, hj, eq, l⟩ := run z hz zy
    have lt : j < 3 := lt_of_not_ge fun h3 =>
      h.no_three he (point_mem (between (i := 3) l (.inl ⟨by omega, h3⟩)))
    interval_cases j <;> omega
  · right
    left
    refine Subset.antisymm ?_ ?_
    swap
    · rw [← he]
      exact basic
    intro z hz
    simp only [mem_insert, mem_singleton]
    by_cases zy : z = y
    · omega
    obtain ⟨j, hj, eq, l⟩ := run z hz zy
    have lt : j < 3 := by
      by_contra! h3
      have hz3 := point_mem (between (i := 3) l (.inl ⟨by omega, h3⟩))
      have hu := h.unit_ne
      obtain ⟨r, hr, dz, dy, _⟩ := h.larger hz3 (by omega) (by omega) (by omega)
      rw [he] at dy
      have du : (r : ℤ) ∣ u := by
        convert dvd_sub dy dz using 1
        ring
      exact hr.not_ge (Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp du))
    interval_cases j <;> omega
  · right
    right
    have f := h.run_of_six he
    have four : c + 4*u ∈ S := by rw [mul_comm]; exact point_mem f
    have three : c + 3*u ∈ S := by
      rw [mul_comm]
      exact point_mem (between (i := 3) f (.inl ⟨by omega, by omega⟩))
    apply Subset.antisymm _ (insert_subset h.root (insert_subset h.unit_mem
      (insert_subset h.two.1 (insert_subset three (insert_subset four
        (singleton_subset_iff.mpr (he ▸ h.tail_mem)))))))
    intro z hz
    simp only [mem_insert, mem_singleton]
    by_cases zy : z = y
    · omega
    obtain ⟨j, hj, eq, l⟩ := run z hz zy
    have lt : j < 5 := by
      by_contra! h5
      have hz5 := point_mem (between (i := 5) l (.inl ⟨by omega, h5⟩))
      have hu := h.unit_ne
      obtain ⟨r, hr, dz, dy, _⟩ := h.larger hz5 (by omega) (by omega) (by omega)
      rw [he] at dy
      have du : (r : ℤ) ∣ u := by
        convert dvd_sub dy dz using 1
        ring
      exact hr.not_ge (Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp du))
    interval_cases j <;> omega

end Lone

def offsets (l r : ℕ) : Block := (Icc (-(l : ℤ)) (r : ℤ)).erase 0

theorem offsets_card (l r : ℕ) : (offsets l r).card = l + r := by
  have h : (0 : ℤ) ∈ Icc (-(l : ℤ)) (r : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [offsets, card_erase_of_mem h, Int.card_Icc]
  omega

theorem in_family (hs : S ∈ singles F c) : S ∈ F :=
  (mem_through.mp (mem_crooked.mp (ProtectedPairs.mem_singles.mp hs).1).1).1

/-- At fixed u, the last two shapes cannot coexist. The six-term row
contains the private triple of the four-term row. -/
theorem positive_unique (hf : Good F) (hs : S ∈ F) (ht : T ∈ F)
    (h : Lone S c u (c + 4*u) ∨ Lone S c u (c + 6*u))
    (k : Lone T c u (c + 4*u) ∨ Lone T c u (c + 6*u)) : S = T := by
  rcases h with h | h <;> rcases k with k | k
  · exact hf.unique hs ht h.root h.unit_mem h.tail_mem k.root k.unit_mem k.tail_mem h.bad
  · refine hf.unique hs ht h.root h.unit_mem h.tail_mem k.root k.unit_mem ?_ h.bad
    rw [mul_comm (4 : ℤ)]
    exact point_mem (k.run_of_six rfl)
  · apply Eq.symm
    refine hf.unique ht hs k.root k.unit_mem k.tail_mem h.root h.unit_mem ?_ k.bad
    rw [mul_comm (4 : ℤ)]
    exact point_mem (h.run_of_six rfl)
  exact hf.unique hs ht h.root h.unit_mem h.tail_mem k.root k.unit_mem k.tail_mem h.bad

/-- One signed offset per row of each type. Retaining the two arm
lengths gives the sharper placement-dependent bound. -/
theorem singles_placed (hf : Good F) (hb : Inside n F) (c : ℤ) :
    (singles F c).card ≤
      2 * (min (c-1).toNat ((n : ℤ)-c).toNat / 2) +
        ((c-1).toNat / 4 + ((n : ℤ)-c).toNat / 4) := by
  let a := min (c-1).toNat ((n : ℤ)-c).toNat / 2
  let l := (c-1).toNat / 4
  let r := ((n : ℤ)-c).toNat / 4
  let A := (singles F c).filter fun S => ∃ u, Lone S c u (c - 2*u)
  let B := (singles F c).filter fun S =>
    ∃ u, Lone S c u (c + 4*u) ∨ Lone S c u (c + 6*u)
  have cover : (singles F c).card ≤ A.card + B.card := by
    apply count_union
    intro S hs
    obtain ⟨u, y, h⟩ := choose_lone hs
    rcases h.options with e | e | e
    · exact .inl (mem_filter.mpr ⟨hs, u, e ▸ h⟩)
    · exact .inr (mem_filter.mpr ⟨hs, u, .inl (e ▸ h)⟩)
    exact .inr (mem_filter.mpr ⟨hs, u, .inr (e ▸ h)⟩)
  have ac : A.card ≤ (offsets a a).card := by
    apply count_cert (fun S u => Lone S c u (c - 2*u))
    · intro S hs
      obtain ⟨hs, u, h⟩ := mem_filter.mp hs
      have h1 := mem_board.mp (hb (in_family hs) h.two.1)
      have h2 := mem_board.mp (hb (in_family hs) h.tail_mem)
      refine ⟨u, mem_erase.mpr ⟨h.unit_ne, mem_Icc.mpr ?_⟩, h⟩
      unfold a
      omega
    intro S hs T ht u _ h k
    exact hf.unique (in_family (mem_filter.mp hs).1) (in_family (mem_filter.mp ht).1)
      h.root h.unit_mem h.tail_mem k.root k.unit_mem k.tail_mem h.bad
  have bc : B.card ≤ (offsets l r).card := by
    apply count_cert (fun S u => Lone S c u (c + 4*u) ∨ Lone S c u (c + 6*u))
    · intro S hs
      obtain ⟨hs, u, h⟩ := mem_filter.mp hs
      have hu : u ≠ 0 := h.elim Lone.unit_ne Lone.unit_ne
      have four : c + 4*u ∈ S := by
        rcases h with h | h
        · exact h.tail_mem
        rw [mul_comm (4 : ℤ)]
        exact point_mem (h.run_of_six rfl)
      have fit := mem_board.mp (hb (in_family hs) four)
      refine ⟨u, mem_erase.mpr ⟨hu, mem_Icc.mpr ?_⟩, h⟩
      unfold l r
      omega
    intro S hs T ht u _ h k
    exact positive_unique hf (in_family (mem_filter.mp hs).1)
      (in_family (mem_filter.mp ht).1) h k
  rw [offsets_card] at ac bc
  change (singles F c).card ≤ 2*a + (l+r)
  omega

theorem singles_strong (hf : Good F) (hb : Inside n F) (hc : c ∈ board n) :
    (singles F c).card ≤ 3 * ((n-1)/4) := by
  have h := singles_placed hf hb c
  rw [mem_board] at hc
  omega

/-- The manuscript's E₁ allowance, with N = n-1. -/
theorem singles_bound (hf : Good F) (hb : Inside n F) (hc : c ∈ board n) :
    (singles F c).card ≤ 3 * ((n-1)/4) + (n-1)/6 :=
  (singles_strong hf hb hc).trans (Nat.le_add_right _ _)

end
end Conjectures.Erdos272.Middle.SinglePair
