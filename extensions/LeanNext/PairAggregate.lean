module

public import LeanNext.PairPivot
public import Conjectures.Erdos272.ReserveGridExCount
public import Conjectures.Erdos272.PairRayRooted

/-!
The exceptional rows and global count of pairs.tex 304–354 and 439–455,
including (eq:pairs-budget). The obstruction list can be any finite set
of witnessed divisors. In particular there is no cutoff at step twelve.
The assigned rows use the largest unblocked step of an unspanned pair,
as required by the short-cell correction of lines 503–526.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PairAggregate
open Finset ReserveGrid PairCells PairWindow PairPivot
open scoped Classical BigOperators
noncomputable section

variable {n d m i j k u σ : ℕ} {c x y P : ℤ} {F : Family} {B I : Finset ℕ}
  {S W : Block} {K : ℕ → Pool}

def Witnessed (F : Family) (c : ℤ) (B : Finset ℕ) : Prop :=
  ∀ k ∈ B, Obstructed F c k

def exceptional (F : Family) (c : ℤ) (B : Finset ℕ) : Family :=
  (source F c).filter (PureBlocked B c)

/-- At the first complete initial segment, some two offsets have only
the new divisor in common. No prime bound is needed to find the segment. -/
theorem first_complete (h : Complete B c S) (hz : ∃ z ∈ S, z ≠ c) :
    ∃ k ∈ B, Complete (upto B k) c S ∧
      ∃ x ∈ S, x ≠ c ∧ ∃ y ∈ S, y ≠ c ∧ (k : ℤ) ∣ x-c ∧ (k : ℤ) ∣ y-c ∧
        ¬ Supports (before B k) c x y := by
  have hfull : before B (B.sup id + 1) = B := by
    apply filter_true_of_mem
    intro i hi
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hex : ∃ a, Complete (before B a) c S := ⟨B.sup id + 1, by rwa [hfull]⟩
  let a := Nat.find hex
  have ha : Complete (before B a) c S := Nat.find_spec hex
  have hpos : 0 < a := by
    obtain ⟨z, hz, hn⟩ := hz
    obtain ⟨i, hi, _⟩ := ha z hz hn z hz hn
    exact (Nat.zero_le i).trans_lt (mem_filter.mp hi).2
  have hn : ¬ Complete (before B (a-1)) c S :=
    Nat.find_min hex (show a-1 < a by omega)
  unfold Complete at hn
  push Not at hn
  obtain ⟨x, hx, xn, y, hy, yn, hn⟩ := hn
  obtain ⟨k, hk, kx, ky⟩ := ha x hx xn y hy yn
  obtain ⟨hk, hka⟩ := mem_filter.mp hk
  have he : a - 1 = k := by
    by_contra hne
    exact hn ⟨k, mem_filter.mpr ⟨hk, by omega⟩, kx, ky⟩
  rw [he] at hn
  have hs : upto B k = before B a := by
    ext i
    simp only [upto, before, mem_filter]
    exact and_congr_right fun _ => by omega
  rw [← hs] at ha
  exact ⟨k, hk, ha, x, hx, xn, y, hy, yn, kx, ky, hn⟩

/-- Every noncentral offset must also carry an earlier divisor, since
the row hits the witness for k. -/
theorem earlier_divisor (hf : Good F) (hs : S ∈ source F c)
    (ho : Obstructed F c k) (h : Complete (upto B k) c S) (hx : x ∈ S) (xn : x ≠ c) :
    ∃ i ∈ before B k, (i : ℤ) ∣ x-c := by
  obtain ⟨ht, hc, _⟩ := mem_source.mp hs
  obtain ⟨Z, hz, hz'⟩ := ho.witness
  obtain ⟨z, hzs, hzz⟩ := hf.hits ht hz ⟨c, hc⟩
  have zn : z ≠ c := fun he => hz' z hzz (by simp [he])
  obtain ⟨i, hi, ix, iz⟩ := h x hx xn z hzs zn
  obtain ⟨hi, hik⟩ := mem_filter.mp hi
  have hne : i ≠ k := by rintro rfl; exact hz' z hzz iz
  exact ⟨i, mem_filter.mpr ⟨hi, lt_of_le_of_ne hik hne⟩, ix⟩

theorem exception_ticket (hf : Good F) (hb : Inside n F) (ho : Witnessed F c B)
    (hs : S ∈ exceptional F c B) :
    ∃ e ∈ exceptions n c B, e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ Spans S c e.1 e.2 := by
  obtain ⟨hs, hblocked⟩ := mem_filter.mp hs
  obtain ⟨ht, hc, hn⟩ := mem_source.mp hs
  obtain ⟨z, hz, zn, _⟩ := private_pair hc hn
  obtain ⟨k, hk, hcomp, x, hx, xn, y, hy, yn, kx, ky, hxy⟩ :=
    first_complete (hblocked.complete hc hn) ⟨z, hz, zn⟩
  have hfree : ¬ Spans S c x y := by
    rintro ⟨T, sub, ⟨a, L⟩, ct, xt, yt⟩
    obtain ⟨w, wt, hw⟩ := L.neighbour ct xt xn
    have := L.pos
    obtain ⟨i, hi, iw⟩ := earlier_divisor hf hs (ho k hk) hcomp (sub wt) (by omega)
    rw [Int.natCast_dvd, hw] at iw
    have idiv := Int.natCast_dvd_natCast.mpr iw
    exact hxy ⟨i, hi, dvd_trans idiv (L.divides ct xt), dvd_trans idiv (L.divides ct yt)⟩
  obtain ⟨i, hi, ix⟩ := earlier_divisor hf hs (ho k hk) hcomp hx xn
  obtain ⟨j, hj, jy⟩ := earlier_divisor hf hs (ho k hk) hcomp hy yn
  have hxl : x ∈ leg n c i k :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨xn, hb ht hx⟩, ix, kx⟩
  have hyl : y ∈ leg n c j k :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨yn, hb ht hy⟩, jy, ky⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · have hb' : i ∈ before B j := mem_filter.mpr ⟨(mem_filter.mp hi).1, hij⟩
    exact ⟨(x,y), mem_biUnion.mpr ⟨k, hk, mem_biUnion.mpr ⟨j, hj,
      mem_biUnion.mpr ⟨i, hb', mem_product.mpr ⟨hxl, hyl⟩⟩⟩⟩, hx, hy, hfree⟩
  · subst j
    exact (hxy ⟨i, hi, ix, jy⟩).elim
  have hb' : j ∈ before B i := mem_filter.mpr ⟨(mem_filter.mp hj).1, hij⟩
  exact ⟨(y,x), mem_biUnion.mpr ⟨k, hk, mem_biUnion.mpr ⟨i, hi,
    mem_biUnion.mpr ⟨j, hb', mem_product.mpr ⟨hyl, hxl⟩⟩⟩⟩, hy, hx, fun h => hfree h.flip⟩

theorem exceptional_bound (hf : Good F) (hb : Inside n F) (ho : Witnessed F c B) :
    (exceptional F c B).card ≤ quota n c B := by
  refine le_trans ?_ (exceptions_count n c B)
  apply count_cert (fun S e => e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ Spans S c e.1 e.2)
  · exact fun _ hs => exception_ticket hf hb ho hs
  intro S hs T ht e _ h1 h2
  obtain ⟨hs, hcs, _⟩ := mem_source.mp (mem_filter.mp hs).1
  obtain ⟨ht, hct, _⟩ := mem_source.mp (mem_filter.mp ht).1
  exact hf.unique hs ht hcs h1.1 h1.2.1 hct h2.1 h2.2.1 h1.2.2

def live (n : ℕ) (B : Finset ℕ) := (Icc 1 n).filter fun d => ¬ Blocked B d

structure Legal (n : ℕ) (c : ℤ) (B : Finset ℕ) (K : ℕ → Pool) : Prop where
  board : ∀ d ∈ live n B, K d ⊆ links c (Conjectures.Erdos272.board n)
  label : ∀ d ∈ live n B, ∀ e ∈ K d, spanStep c e = d

def routed (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (K : ℕ → Pool) : Family :=
  (live n B).biUnion fun d => PairCells.assigned F c B d (K d)

def leftover (n : ℕ) (c : ℤ) (B : Finset ℕ) (K : ℕ → Pool) : Pool :=
  links c (board n) \ (blockPool n c B ∪ (live n B).biUnion K)

/-- Even if smaller unblocked pairs could also pay, a row in routed
is counted at only one step. -/
theorem routed_card (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (K : ℕ → Pool) :
    (routed F n c B K).card = ∑ d ∈ live n B, (PairCells.assigned F c B d (K d)).card := by
  refine le_antisymm card_biUnion_le ?_
  apply count_disjoint
  · exact fun d hd _ hs => mem_biUnion.mpr ⟨d, hd, hs⟩
  exact fun _ _ _ _ _ hs ht => assigned_unique hs ht

/-- The remaining rooted crooked rows have private pairs in the
unreserved board pool. The step found by maximality belongs to live
because one of its pairs is already in the union of reservations. -/
theorem remainder (hf : Good F) (hb : Inside n F) (hk : Legal n c B K) :
    (source F c \ (exceptional F c B ∪ routed F n c B K)).card ≤
      (leftover n c B K).card := by
  apply count_crooked (c := c) hf
  · exact fun _ hs => (mem_source.mp (mem_sdiff.mp hs).1).1
  · exact fun _ hs => (mem_source.mp (mem_sdiff.mp hs).1).2.1
  intro S hs
  obtain ⟨hs, hn⟩ := mem_sdiff.mp hs
  have hex : ¬ PureBlocked B c S :=
    fun h => hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hs, h⟩)))
  unfold PureBlocked at hex
  push Not at hex
  by_contra hnone
  have enter (e : Pair) (he : Free S c e) (hclear : ¬ Blocked B (spanStep c e)) :
      spanStep c e ∈ live n B ∧ e ∈ K (spanStep c e) := by
    have hres : e ∈ (live n B).biUnion K := by
      by_contra hnr
      have he' := links_mono c (hb (mem_source.mp hs).1) he.1
      exact hnone ⟨e, mem_sdiff.mpr ⟨he', fun h =>
        (mem_union.mp h).elim (fun hb' => hclear (mem_filter.mp hb').2) hnr⟩, he⟩
    obtain ⟨d, hd, hed⟩ := mem_biUnion.mp hres
    rw [hk.label d hd e hed]
    exact ⟨hd, hed⟩
  obtain ⟨d, _, hroute⟩ := assign_max hs K hex (fun e he hcl => (enter e he hcl).2)
  obtain ⟨_, ⟨e, he, heq⟩, hclear, _⟩ := mem_filter.mp hroute
  have hd := (enter e he (by rwa [heq])).1
  rw [heq] at hd
  exact hn (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨d, hd, hroute⟩)))

theorem leftover_count (hc : c ∈ board n) (hk : Legal n c B K) :
    (leftover n c B K).card + ((blockPool n c B).card + ∑ d ∈ live n B, (K d).card) =
      (n - 1).choose 2 := by
  have hcard : ((live n B).biUnion K).card = ∑ d ∈ live n B, (K d).card := by
    refine le_antisymm card_biUnion_le ?_
    apply count_disjoint
    · exact fun d hd _ he => mem_biUnion.mpr ⟨d, hd, he⟩
    exact fun d hd t ht e he he' => (hk.label d hd e he).symm.trans (hk.label t ht e he')
  have hsub : blockPool n c B ∪ (live n B).biUnion K ⊆ links c (board n) :=
    union_subset (filter_subset ..) (biUnion_subset.mpr hk.board)
  have hdis : Disjoint (blockPool n c B) ((live n B).biUnion K) := by
    apply disjoint_left.mpr
    intro e hb he
    obtain ⟨d, hd, he⟩ := mem_biUnion.mp he
    have hblocked := (mem_filter.mp hb).2
    rw [hk.label d hd e he] at hblocked
    exact (mem_filter.mp hd).2 hblocked
  have h := card_sdiff_add_card_eq_card hsub
  rw [card_union_of_disjoint hdis, hcard, links_card hc, card_board] at h
  exact h

/-- The second bound on C₀ in pairs.tex 439–444, without subtraction
of natural numbers. -/
theorem global_count (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (ho : Witnessed F c B) (hk : Legal n c B K) :
    (source F c).card + (blockPool n c B).card + (∑ d ∈ live n B, (K d).card) ≤
      (n - 1).choose 2 + quota n c B +
        ∑ d ∈ live n B, (PairCells.assigned F c B d (K d)).card := by
  have h1 := exceptional_bound hf hb ho
  have h2 := remainder hf hb hk
  have h3 := leftover_count hc hk
  have h4 := card_le_card_sdiff_add_card (s := source F c)
    (t := exceptional F c B ∪ routed F n c B K)
  have h5 := card_union_le (exceptional F c B) (routed F n c B K)
  rw [routed_card] at h5
  omega

/-- V, the regular rows with blocked steps. -/
def blockedRows (F : Family) (n : ℕ) (B : Finset ℕ) : ℕ :=
  ∑ d ∈ (Icc 1 n).filter (Blocked B), (byStep (regular F) d).card

theorem split_steps (hb : Inside n F) (B : Finset ℕ) :
    (regular F).card = blockedRows F n B +
      ∑ d ∈ live n B, (byStep (regular F) d).card := by
  rw [steps_count hb]
  exact (sum_filter_add_sum_filter_not (Icc 1 n) (Blocked B)
    (fun d => (byStep (regular F) d).card)).symm

def stepPrice (F : Family) (c : ℤ) (B : Finset ℕ) (u d : ℕ) (R : Pool) : ℤ :=
  (u : ℤ) * (byStep (regular F) d).card +
    100 * (((PairCells.assigned F c B d R).card : ℤ) - R.card)

def fixedCost (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (u : ℕ) : ℤ :=
  100 * ((quota n c B : ℤ) - (blockPool n c B).card) + (u : ℤ) * blockedRows F n B

/-- E(u) from (eq:pairs-budget). The signed terms are essential. -/
def budget (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (u : ℕ) (K : ℕ → Pool) : ℤ :=
  fixedCost F n c B u + ∑ d ∈ live n B, stepPrice F c B u d (K d)

def target (n m u σ : ℕ) : ℤ :=
  (u : ℤ) * (((n - 1) / 4 + 1 + σ : ℕ) : ℤ) +
    ((u : ℤ) - 100) * (((n - 1 - m).choose 2 : ℕ) : ℤ)

theorem sum_price (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (u : ℕ) (K : ℕ → Pool) :
    (∑ d ∈ live n B, stepPrice F c B u d (K d)) =
      (u : ℤ) * ((∑ d ∈ live n B, (byStep (regular F) d).card : ℕ) : ℤ) +
      100 * (((∑ d ∈ live n B, (PairCells.assigned F c B d (K d)).card : ℕ) : ℤ) -
        ((∑ d ∈ live n B, (K d).card : ℕ) : ℤ)) := by
  simp only [stepPrice, sum_add_distrib, ← mul_sum, sum_sub_distrib, Nat.cast_sum]

private theorem combine {a b t v D H J T : ℕ} (u : ℕ)
    (h : a + D + J ≤ b + H + T) :
    100 * (a : ℤ) + (u : ℤ) * ((v : ℤ) + t) ≤
      100 * (b : ℤ) + (100 * ((H : ℤ) - D) + (u : ℤ) * v +
        ((u : ℤ) * t + 100 * ((T : ℤ) - J))) := by
  zify at h
  linarith

theorem weighted (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (ho : Witnessed F c B) (hk : Legal n c B K) (u : ℕ) :
    100 * ((source F c).card : ℤ) + (u : ℤ) * (regular F).card ≤
      100 * (((n - 1).choose 2 : ℕ) : ℤ) + budget F n c B u K := by
  rw [budget, fixedCost, sum_price, split_steps hb B, Nat.cast_add]
  exact combine u (global_count hf hb hc ho hk)

theorem family_count (hσ : (tiny F).card + (crooked (avoids F c)).card + σ ≤ n) :
    F.card + σ ≤ n + ((source F c).card + (regular F).card) := by
  have ht : through (crooked F) c = source F c := by
    ext S
    rw [mem_through, mem_crooked, mem_source]
    tauto
  have ha : avoids (crooked F) c = crooked (avoids F c) := by
    ext S
    rw [mem_avoids, mem_crooked, mem_crooked, mem_avoids]
    tauto
  have h1 := split_through (crooked F) c
  rw [ht, ha] at h1
  have h2 := split_regular F
  omega

private theorem combine_star {a b t v r : ℕ} {E : ℤ}
    (hu : 100 ≤ u) (hstar : a + t ≤ b) (hbig : b + r ≤ a + v)
    (h : 100 * (a : ℤ) + (u : ℤ) * v ≤ 100 * (b : ℤ) + E) :
    (u : ℤ) * r + ((u : ℤ) - 100) * t ≤ E := by
  zify at hstar hbig
  have h1 := mul_le_mul_of_nonneg_left hstar (show (0 : ℤ) ≤ (u : ℤ) - 100 by omega)
  have h2 := mul_le_mul_of_nonneg_left hbig (Int.natCast_nonneg u)
  linarith only [h1, h2, h]

/-- The strict test in (eq:pairs-budget) suffices. Any actual avoiding
row W is valid for the star estimate, without a minimality assumption. -/
theorem budget_suffices (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (ho : Witnessed F c B) (hk : Legal n c B K) (hw : W ∈ avoids F c)
    (hσ : (tiny F).card + (crooked (avoids F c)).card + σ ≤ n)
    (hu : 100 ≤ u) (ht : budget F n c B u K < target n W.card u σ) :
    F.card ≤ szabo n := by
  by_contra! h
  have hstar : (source F c).card + (n - 1 - W.card).choose 2 ≤ (n - 1).choose 2 :=
    PairRay.rooted hf hb hc hw
  have hbase := base_decomp hc
  rw [links_card hc, card_board] at hbase
  have hsize := family_count hσ
  unfold szabo at h
  have hbig : (n - 1).choose 2 + ((n - 1) / 4 + 1 + σ) ≤
      (source F c).card + (regular F).card := by omega
  exact ht.not_ge (combine_star hu hstar hbig (weighted hf hb hc ho hk u))

/-- Finite price tests at one step. The through-only alternative has
no overlap. The mixed alternative is tested on every feasible window
obeying the pivot cutoff. -/
def StepBound (n m d u : ℕ) (c P : ℤ) (B : Finset ℕ) (a : ℤ) : Prop :=
  (throughMax u (leftLimit c d) (reach P d) (rightLimit n c d) ∅ : ℤ) ≤ a ∧
    ∀ α p q β, Feasible m (rightLimit n c d) α p q β (reach P d) →
      p ≤ P / (d : ℤ) → corrected u m d (leftLimit c d) B α p q β (reach P d) ≤ a

theorem through_only {l r : ℕ} {V : Pool} {g : ℤ}
    (hv : Grid V l r ∨ (V = ∅ ∧ l = 0 ∧ r = 0))
    (hr : ∀ e ∈ V, g ≤ e.2) (hu : 100 ≤ u) :
    (u : ℤ) * V.card - 100 * ((bills V l r).card : ℤ) ≤ throughTerm u g ∅ l r := by
  have h := through_bound hv hr hu
  zify at h
  have hx := Int.natCast_nonneg (primitiveCount (∅ ∩ Icc 1 (r : ℤ)))
  unfold throughTerm
  linarith only [h, hx]

set_option maxHeartbeats 800000 in
theorem choose_step {a : ℤ} (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hr : Right F c) (hp : Chosen F n m c P)
    (hd : 0 < d) (ha : Aligned F c d) (hu : 100 ≤ u)
    (ht : StepBound n m d u c P B a) :
    ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      stepPrice F c B u d R ≤ a := by
  by_cases hv : (visitors F c d).Nonempty
  · obtain ⟨α, p, q, β, l, r, hw, _, hfeas, hcut, _, _, hprice⟩ :=
      priced hf hb hc hm hr hp hd ha hv hu B
    have hs := mixed_slot hf hb hc hd ha hw l r
    refine ⟨_, hs.board, hs.label, ?_⟩
    rw [stepPrice, ← visitors_roots F c d, Nat.cast_add]
    unfold contribution rowsAt at hprice
    exact hprice.trans (ht.2 _ _ _ _ hfeas hcut)
  obtain ⟨l, r, hgrid, _⟩ := root_bounds hb hc d
  have hs := pure_slot hf hb c hd l r
  refine ⟨_, hs.board, hs.label, ?_⟩
  have he := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hv)
  have hempty := Subset.antisymm (assigned_sub (B := B) hs) (empty_subset _)
  have hprice := through_only hgrid (root_reach hp.common d) hu
  rw [(roots_slice F c d).count] at hprice
  rw [stepPrice, ← visitors_roots F c d, he, Nat.add_zero, hempty, card_empty,
    Nat.cast_zero, zero_sub, mul_neg, ← sub_eq_add_neg, card_image_of_injective _ (pair_inj c hd)]
  apply hprice.trans
  apply le_trans _ ht.1
  obtain ⟨hl, hr'⟩ := root_limits hb hd hgrid
  rcases hgrid with hgrid | ⟨_, rfl, rfl⟩
  · obtain ⟨e, he', hlast⟩ := hgrid.right
    exact through_le_max hl ((root_reach hp.common d e he').trans_eq hlast)
      (Int.ofNat_le.mpr hr') u ∅
  rw [through_zero (reach_pos hp.pos hd)]
  exact Int.natCast_nonneg _

/-- Choose all board reservations simultaneously at the same pivot
and multiplier. The resulting upper bound contains no family-dependent
cell counts except the costs of the blocked steps and their exceptions. -/
theorem aggregate {cap : ℕ → ℤ} (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hr : Right F c) (hp : Chosen F n m c P)
    (ha : ∀ d ∈ live n B, Aligned F c d) (hu : 100 ≤ u)
    (ht : ∀ d ∈ live n B, StepBound n m d u c P B (cap d)) :
    ∃ K, Legal n c B K ∧ budget F n c B u K ≤ fixedCost F n c B u + ∑ d ∈ live n B, cap d := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧ stepPrice F c B u d R ≤ cap d := by
    by_cases hd : d ∈ live n B
    · obtain ⟨R, hR⟩ := choose_step hf hb hc hm hr hp (mem_Icc.mp (mem_filter.mp hd).1).1
        (ha d hd) hu (ht d hd)
      exact ⟨R, fun _ => hR⟩
    exact ⟨∅, fun h => (hd h).elim⟩
  choose K h using one
  refine ⟨K, ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2.1⟩, ?_⟩
  unfold budget
  exact add_le_add le_rfl (sum_le_sum fun d hd => (h d hd).2.2)

/-- Pivoted form of the complete sufficient test. The numerical
hypothesis ranges over offsets, weights and per-step upper values,
with no assigned rows, through extents or reservations supplied. -/
theorem pivot_test (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hw : W ∈ avoids F c) (h3 : 3 ≤ W.card)
    (hm : ∀ I ∈ avoids F c, W.card ≤ I.card)
    (hσ : (tiny (through F c)).card + (crooked (avoids F c)).card + σ ≤ n)
    (hr : Right F c) (hex : ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty)
    (ho : Witnessed F c B) (ha : ∀ d ∈ live n B, Aligned F c d)
    (checks : ∀ P : ℤ, 1 ≤ P → P ≤ (n : ℤ) - c - W.card + 1 →
      ∃ u : ℕ, 100 ≤ u ∧ ∃ cap : ℕ → ℤ,
        (∀ d ∈ live n B, StepBound n W.card d u c P B (cap d)) ∧
        fixedCost F n c B u + (∑ d ∈ live n B, cap d) < target n W.card u σ) :
    F.card ≤ szabo n := by
  obtain ⟨d, hd, hne⟩ := hex
  obtain ⟨P, hp⟩ := choose_pivot hf hb hm hr hd hne
  obtain ⟨u, hu, cap, ht, htotal⟩ := checks P hp.pos hp.top
  obtain ⟨K, hk, hcost⟩ := aggregate hf hb hc hm hr hp ha hu ht
  have hsub : tiny F ⊆ tiny (through F c) := by
    intro S hs
    obtain ⟨hs, hsize⟩ := mem_tiny.mp hs
    refine mem_tiny.mpr ⟨mem_through.mpr ⟨hs, ?_⟩, hsize⟩
    by_contra hn
    have := hm S (mem_avoids.mpr ⟨hs, hn⟩)
    omega
  have := card_le_card hsub
  exact budget_suffices hf hb hc ho hk hw (σ := σ) (by omega) hu (hcost.trans_lt htotal)

end
end Conjectures.Erdos272.Middle.PairAggregate
