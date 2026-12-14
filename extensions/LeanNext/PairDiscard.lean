module

public import LeanNext.PairFlags
public import LeanNext.AvoidanceHeight

/-!
The discarded rows for a star of at least two pairs, pairs.tex
528–546 and 598–640. We use every position common to the avoiders,
so the pair bounds also hold for leaves whose pair is absent. The
ordinary-interval and fixed-progression arguments are in ReducedPairs.
The last theorem supplies the discarded-row input to PairFlags.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PairDiscard
open Finset ReducedPairs AvoidanceHeight
open scoped Classical BigOperators
noncomputable section

variable {n m s v σ : ℕ} {F : Family} {W L : Block} {c x y : ℤ}

/-- Crooked avoiders through two specified common positions can use
only private points outside the union of regular avoiders or else a
divisor charge from (eq:pairs-exc). -/
theorem outside_union (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hx : x ∈ available F c n) (hy : y ∈ available F c n) (hne : x ≠ y) :
    (crooked (avoids F c)).card + ((regular (avoids F c)).biUnion id).card ≤
      n - 1 + PairRay.exceptionCost (y - x).natAbs := by
  let G := crooked (avoids F c)
  let D := (board n).erase c
  let A := (regular (avoids F c)).biUnion id
  have sub : G ⊆ avoids F c := filter_subset ..
  have sub' := sub.trans (avoids_sub F c)
  have hax := (mem_available.mp hx).2
  have hay := (mem_available.mp hy).2
  have hxs : Star G x := fun S hs => hax S (sub hs)
  have hys : Star G y := fun S hs => hay S (sub hs)
  have ha : A ⊆ D := by
    intro z hz
    obtain ⟨S, hs, hzs⟩ := mem_biUnion.mp hz
    exact off hb (regular_sub _ hs) hzs
  have hbad := PairRay.exceptional (hf.sub sub') hxs hys hne
  have hrest : (G.filter fun S => AP (S.filter (Spans S x y))).card ≤ (D \ A).card := by
    apply count_cert (fun S z => z ∈ S ∧ ¬ Spans S x y z)
    · intro S hs
      obtain ⟨hs, hap⟩ := mem_filter.mp hs
      obtain ⟨z, hz, hn⟩ : ∃ z ∈ S, ¬ Spans S x y z := by
        by_contra! h
        have he : S.filter (Spans S x y) = S := filter_true_of_mem h
        rw [he] at hap
        exact (mem_crooked.mp hs).2 hap
      refine ⟨z, mem_sdiff.mpr ⟨off hb (sub hs) hz, ?_⟩, hz, hn⟩
      intro hit
      obtain ⟨T, ht, hzt⟩ := mem_biUnion.mp hit
      obtain ⟨ht, htap, _⟩ := mem_regular.mp ht
      have he := hf.unique (sub' hs) (avoids_sub _ _ ht) (hxs hs) (hys hs) hz
        (hax T ht) (hay T ht) hzt hn
      exact (mem_crooked.mp hs).2 (he.symm ▸ htap)
    intro S hs T ht z _ hz hz'
    have hs' := (mem_filter.mp hs).1
    have ht' := (mem_filter.mp ht).1
    exact hf.unique (sub' hs') (sub' ht') (hxs hs') (hys hs') hz.1
      (hxs ht') (hys ht') hz'.1 hz.2
  have htotal : (G.filter fun S => AP (S.filter (Spans S x y))).card +
      (G.filter fun S => ¬ AP (S.filter (Spans S x y))).card = G.card :=
    card_filter_add_card_filter_not _
  have hd : D.card = n - 1 := by unfold D; rw [card_erase_of_mem hc, card_board]
  have hu := card_sdiff_add_card_eq_card ha
  change G.card + A.card ≤ _
  omega

/-- An actual regular avoider has at least m points. A counterexample
with two common positions necessarily has such an avoider. -/
theorem gap_bound (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (hm : ∀ I ∈ avoids F c, m ≤ I.card)
    (hx : x ∈ available F c n) (hy : y ∈ available F c n) (hne : x ≠ y) :
    (crooked (avoids F c)).card ≤ n - 1 - m + PairRay.exceptionCost (y - x).natAbs := by
  have hmany : 2 ≤ (available F c n).card := one_lt_card.mpr ⟨x, hx, y, hy, hne⟩
  have hh := regular_required hf hb hc big hmany
  obtain ⟨S, hs⟩ := card_pos.mp (show 0 < (regular (avoids F c)).card by omega)
  have hsub : S ⊆ (regular (avoids F c)).biUnion id :=
    fun _ hz => mem_biUnion.mpr ⟨S, hs, hz⟩
  have hsize := (hm S (regular_sub _ hs)).trans (card_le_card hsub)
  have := outside_union hf hb hc hx hy hne
  omega

/-- Uniform form of (eq:pairs-large). For smaller minima the trivial
value N is justified here by the two-leaf fixed-progression bound. -/
def heightCap (n m : ℕ) : ℕ :=
  if n + 3 ≤ 2 * m then
    min (n - 1) (max (2 * (n - 2) / (2 * m - n - 1)) ((n - 2) * (n - m) / (m - 2)))
  else n - 1

theorem height_bound (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (hm : ∀ I ∈ avoids F c, m ≤ I.card)
    (many : 2 ≤ (tiny (through F c)).card) :
    (crooked (avoids F c)).card ≤ heightCap n m := by
  have hbase := (rooted_pairs hf hb hc big many).2
  unfold heightCap
  split
  next ht =>
    have hmany := gap_many hf hb hc big
    obtain ⟨S, hs⟩ := card_pos.mp (show 0 < (avoids F c).card by omega)
    have hs' := (hm S hs).trans (card_le_card (off hb hs))
    rw [card_erase_of_mem hc, card_board] at hs'
    have hmn : m < n := by have := mem_board.mp hc; omega
    have he : (edges ((board n).erase c)).card ≤ n - 2 := by
      have h := edge_bound ((board n).erase c)
      rw [card_erase_of_mem hc, card_board] at h
      omega
    apply le_min (by omega)
    exact (pairs_large hf hb hc hm ht hmn).trans ((min_le_right ..).trans
      (max_le_max (Nat.div_le_div_right (Nat.mul_le_mul_left 2 he))
        (Nat.div_le_div_right (Nat.mul_le_mul_right (n - m) he))))
  omega

theorem prime_cost {p : ℕ} (hp : Nat.Prime p) : PairRay.exceptionCost p = 2 := by
  have hd : p.divisors = {1, p} := by
    ext i
    rw [Nat.mem_divisors, Nat.dvd_prime hp, mem_insert, mem_singleton]
    exact and_iff_left hp.ne_zero
  rw [PairRay.exceptionCost, hd, sum_insert (by simp [hp.ne_one.symm]), sum_singleton]
  simp [hp.primeFactors]

/-- A star with more than 1+⌊N/4⌋ rooted pairs has two common positions
of gap two or three. We use consecutive terms of the full common grid. -/
theorem dense_bound (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (hm : ∀ I ∈ avoids F c, m ≤ I.card)
    (hd : 1 + (n - 1) / 4 < (tiny (through F c)).card) :
    (crooked (avoids F c)).card ≤ n - 1 - m + 2 := by
  have hcount := tiny_count hf hb (through_sub F c) (star_through F c)
  have hmny : 2 ≤ (available F c n).card := by omega
  obtain ⟨ha, hstep⟩ := common_grid hf hb hc big hmny
  have hsub : available F c n ⊆ board n := filter_subset ..
  have hwidth := (ha.line.bounds hsub).2.2
  have hsmall : step (available F c n) ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left ((available F c n).card - 1) h
    omega
  obtain ⟨x, hx, z, hz, hne⟩ := one_lt_card.mp hmny
  obtain ⟨y, hy, he⟩ := ha.line.neighbour hx hz hne.symm
  have hp : Nat.Prime (step (available F c n)) := by
    rcases show step (available F c n) = 2 ∨ step (available F c n) = 3 by omega with h | h
    · rw [h]; exact Nat.prime_two
    rw [h]; exact Nat.prime_three
  have h := gap_bound hf hb hc big hm hx hy (by omega)
  rwa [he, prime_cost hp] at h

/-- The uniform saving of pairs.tex 617–631, retaining the always
available unit from the two-pair star even if the formula gives zero. -/
def saving (n m : ℕ) : ℕ :=
  if n + 3 ≤ 2 * m then
    max 1 (min (n - 1 - (n - 1) / 4 - heightCap n m) (m - (n + 1) / 2 - 2))
  else 1

theorem discard (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (hw : W ∈ avoids F c)
    (hm : ∀ I ∈ avoids F c, W.card ≤ I.card)
    (many : 2 ≤ (tiny (through F c)).card) :
    (tiny (through F c)).card + (crooked (avoids F c)).card + saving n W.card ≤ n := by
  obtain ⟨hs, hbase⟩ := rooted_pairs hf hb hc big many
  have hmin := card_le_card (off hb hw)
  rw [card_erase_of_mem hc, card_board] at hmin
  unfold saving
  split
  · by_cases hd : 1 + (n - 1) / 4 < (tiny (through F c)).card
    · have := dense_bound hf hb hc big hm hd
      omega
    have := height_bound hf hb hc big hm many
    omega
  omega

private theorem width_count (x : ℤ) (q : ℕ) : (Icc x (x + q)).card = q + 1 := by
  rw [Int.card_Icc]
  omega

/-- A closest pair bound for any ordered set of at least s points.
If the gap were larger, the equal-length intervals starting at all
but the last point would be disjoint and too long for their span. -/
theorem close_pair (hs : 2 ≤ s) (hl : s ≤ L.card) :
    ∃ x ∈ L, ∃ y ∈ L, x < y ∧ (y - x).natAbs ≤ (hi L - lo L).natAbs / (s - 1) := by
  let q := (hi L - lo L).natAbs / (s - 1)
  have hne : L.Nonempty := card_pos.mp (by omega)
  have hw := lo_le (hi_mem hne)
  by_contra! hn
  have wide (x : ℤ) (hx : x ∈ L) (y : ℤ) (hy : y ∈ L) (hxy : x < y) :
      x + q < y := by
    have h : q < (y - x).natAbs := hn x hx y hy hxy
    omega
  let A := L.erase (hi L)
  let R := fun x : ℤ => Icc x (x + q)
  have hpack : (∑ x ∈ A, (R x).card) ≤ (Ico (lo L) (hi L)).card := by
    apply count_disjoint
    · intro x hx z hz
      obtain ⟨hneq, hx⟩ := mem_erase.mp hx
      have htop := wide x hx (hi L) (hi_mem hne) (lt_of_le_of_ne (le_hi hx) hneq)
      obtain ⟨h1, h2⟩ := mem_Icc.mp hz
      exact mem_Ico.mpr ⟨(lo_le hx).trans h1, h2.trans_lt htop⟩
    intro x hx y hy z hzx hzy
    have hx' := (mem_erase.mp hx).2
    have hy' := (mem_erase.mp hy).2
    have h1 := mem_Icc.mp hzx
    have h2 := mem_Icc.mp hzy
    rcases lt_trichotomy x y with h | h | h
    · have := wide x hx' y hy' h
      omega
    · exact h
    have := wide y hy' x hx' h
    omega
  have hc (x : ℤ) : (R x).card = q + 1 := width_count x q
  have ha : A.card = L.card - 1 := card_erase_of_mem (hi_mem hne)
  simp only [hc, sum_const, smul_eq_mul, ha, Int.card_Ico] at hpack
  have hmul := Nat.mul_le_mul_right (q + 1) (Nat.sub_le_sub_right hl 1)
  have hlt : (hi L - lo L).natAbs < (s - 1) * (q + 1) := by
    rw [Nat.mul_comm, Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add (show 0 < s - 1 by omega)
  omega

def spanPenalty (s v : ℕ) : ℕ :=
  min (PairRay.exceptionCost v) ((Icc 2 (v / (s - 1))).sup PairRay.exceptionCost)

/-- The endpoint and closest-pair refinement of pairs.tex 632–640.
L may be the actual leaves or a larger subset of the common grid. -/
theorem span_bound (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (hm : ∀ I ∈ avoids F c, m ≤ I.card)
    (many : 2 ≤ s) (hl : s ≤ L.card) (hsub : L ⊆ available F c n) :
    (crooked (avoids F c)).card ≤ n - 1 - m + spanPenalty s (hi L - lo L).natAbs := by
  have hsize := many.trans hl
  have hne := card_pos.mp (show 0 < L.card by omega)
  have hspan := gap_bound hf hb hc big hm (hsub (lo_mem hne)) (hsub (hi_mem hne))
    (card_ge_two.mp hsize).ne
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := close_pair many hl
  have hclose := gap_bound hf hb hc big hm (hsub hx) (hsub hy) hxy.ne
  obtain ⟨ha, hstep⟩ := common_grid hf hb hc big (hsize.trans (card_le_card hsub))
  have hd := Int.natCast_dvd.mp (ha.line.divides (hsub hx) (hsub hy))
  have hlo := hstep.trans (Nat.le_of_dvd (show 0 < (y - x).natAbs by omega) hd)
  have hcost := Finset.le_sup (s := Icc 2 ((hi L - lo L).natAbs / (s - 1)))
    (f := PairRay.exceptionCost) (mem_Icc.mpr ⟨hlo, hdist⟩)
  unfold spanPenalty
  omega

def spanSaving (n m s v : ℕ) : ℕ :=
  max (saving n m) (n - s - min (heightCap n m) (n - 1 - m + spanPenalty s v))

theorem discard_span (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (hw : W ∈ avoids F c)
    (hm : ∀ I ∈ avoids F c, W.card ≤ I.card)
    (many : 2 ≤ (tiny (through F c)).card)
    (hl : (tiny (through F c)).card ≤ L.card) (hsub : L ⊆ available F c n) :
    (tiny (through F c)).card + (crooked (avoids F c)).card +
      spanSaving n W.card (tiny (through F c)).card (hi L - lo L).natAbs ≤ n := by
  have h1 := discard hf hb hc big hw hm many
  have h2 := height_bound hf hb hc big hm many
  have h3 := span_bound hf hb hc big hm many hl hsub
  unfold spanSaving
  omega

/-- Uniform star test at the canonical witness. The explicit upper
limit on σ permits testing a smaller integer saving as well. -/
theorem star_checks (w : WorstPoint.Witness F n c W) (high : 3 ≤ W.card)
    (many : 2 ≤ (tiny (through F c)).card) (hs : σ ≤ saving n W.card)
    (left : PairFlags.BothChecks n W.card (tiny (through F c)).card σ c)
    (right : PairFlags.BothChecks n W.card (tiny (through F c)).card σ (mirror n c)) :
    F.card ≤ szabo n := by
  by_contra! big
  have h := discard w.good w.inside w.point big w.misses w.lower many
  exact big.not_ge (PairFlags.flags_suffice w.good w.inside w.point w.misses high w.lower
    ((Nat.add_le_add le_rfl hs).trans h) left right)

/-- The same test using the span of a specified leaf set L. -/
theorem star_span_checks (w : WorstPoint.Witness F n c W) (high : 3 ≤ W.card)
    (many : 2 ≤ (tiny (through F c)).card)
    (hl : (tiny (through F c)).card ≤ L.card) (hsub : L ⊆ available F c n)
    (hs : σ ≤ spanSaving n W.card (tiny (through F c)).card (hi L - lo L).natAbs)
    (left : PairFlags.BothChecks n W.card (tiny (through F c)).card σ c)
    (right : PairFlags.BothChecks n W.card (tiny (through F c)).card σ (mirror n c)) :
    F.card ≤ szabo n := by
  by_contra! big
  have h := discard_span w.good w.inside w.point big w.misses w.lower many hl hsub
  exact big.not_ge (PairFlags.flags_suffice w.good w.inside w.point w.misses high w.lower
    ((Nat.add_le_add le_rfl hs).trans h) left right)

end
end Conjectures.Erdos272.Middle.PairDiscard
