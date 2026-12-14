module

public import LeanNext.MiddleBridge
public import LeanNext.StarNumerics
public import LeanNext.StarLeaves
public import LeanNext.TriangleBridge
public import LeanNext.TriangleCheck

/-!
paper/tex/pairs.tex, Proposition pairs-pre. For a star the price test
uses the actual leaf span and the generally larger common progression.
All remaining k=2 checks are independent of the family.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PairBridge
open Finset WorstPoint PairShape
open scoped BigOperators Classical
noncomputable section

variable {n m s a g v : ℕ} {F : Family} {c x y : ℤ} {W L A : Block}

/-- s is the number of pairs, v their leaf span. There are a common
positions with extremes x,y and step g. Take every justified saving. -/
def saving (n m s a g v : ℕ) (x y : ℤ) : ℕ :=
  max (max (PairDiscard.spanSaving n m s v)
           (PairDiscard.spanSaving n m a (y-x).natAbs))
      (max (1+a-s) (n-s-(n-1-m+PairRay.exceptionCost g)))

/-- The domain after the unconditional height estimate and the
direct A(n) comparison. It mentions no family and no unknown counts
apart from integer indices in explicit finite ranges. -/
structure Domain (n m s a g v : ℕ) (c x y : ℤ) : Prop where
  point : c ∈ board n
  high : 3 ≤ m
  restricted : m ≤ 1 + n/2
  short : 4*m < 3*n
  threshold : StarNumerics.threshold n < m
  pairs : 2 ≤ s
  count : s ≤ a
  minimum : a ≤ m
  sparse : 2*a ≤ n+1
  positive : 2 ≤ g
  first : 1 ≤ x
  last : y ≤ n
  order : x < y
  span : y-x = ((a:ℤ)-1)*g
  center : ¬ (x ≤ c ∧ c ≤ y ∧ (g:ℤ) ∣ c-x)
  leafGrid : g ∣ v
  lower : g*(s-1) ≤ v
  upper : v ≤ (y-x).natAbs
  direct : (n-1)/4 + (n-1-m).choose 2 + saving n m s a g v x y < TripleEnd.apCost n

/-- The unresolved star test has just integer parameters. The
orientation is already chosen before these parameters are read. -/
def StarChecks (n : ℕ) : Prop :=
  ∀ m s a g v : ℕ, ∀ c x y : ℤ, Domain n m s a g v c x y →
    StarLeaves.Checks n m g (saving n m s a g v x y) c x y

theorem leaf_span (line : Line A g) (many : 2 ≤ s) (hs : s = L.card) (sub : L ⊆ A) :
    g ∣ (hi L-lo L).natAbs ∧ g*(s-1) ≤ (hi L-lo L).natAbs ∧
      (hi L-lo L).natAbs ≤ (hi A-lo A).natAbs := by
  have he := card_pos.mp (show 0 < L.card by omega)
  have hx := sub (lo_mem he)
  have hy := sub (hi_mem he)
  have lower := lo_le hx
  have upper := le_hi hy
  have order := card_ge_two.mp (show 2 ≤ L.card by omega)
  refine ⟨Int.natCast_dvd.mp (line.divides hx hy),?_,by omega⟩
  obtain ⟨i,hi',j,hj,hij,short⟩ := PairDiscard.close_pair many hs.le
  have dv := Int.natCast_dvd.mp (line.divides (sub hi') (sub hj))
  exact (Nat.le_div_iff_mul_le (show 0 < s-1 by omega)).mp
    ((Nat.le_of_dvd (show 0 < (j-i).natAbs by omega) dv).trans short)

theorem discard (w : Witness F n c W) (star : PairStar F n c W)
    (big : szabo n < F.card) (line : Line (available F c n) g) :
    let L := rays F n c
    let A := available F c n
    let s := (tiny (through F c)).card
    s + (crooked (avoids F c)).card +
      saving n W.card s A.card g (hi L-lo L).natAbs (lo A) (hi A) ≤ n := by
  have sub := rays_available w
  have many := star.leaves.trans (card_le_card sub)
  have count := (rays_card w).symm.le.trans (card_le_card sub)
  have hl := PairDiscard.discard_span w.good w.inside w.point big w.misses w.lower
    star.many (rays_card w).symm.le sub
  have ha := PairDiscard.discard_span w.good w.inside w.point big w.misses w.lower
    star.many count (Subset.rfl : available F c n ⊆ available F c n)
  have hs := (ReducedPairs.leaf_reduction w.good w.inside w.point big many).2
  have hx := lo_mem line.ne
  have hy := line.next hx (hi_mem line.ne) (card_ge_two.mp many)
  have hp := line.pos
  have extra := PairDiscard.span_bound w.good w.inside w.point big w.lower many
    le_rfl (Subset.rfl : available F c n ⊆ available F c n)
  have hg := PairDiscard.gap_bound w.good w.inside w.point big w.lower hx hy
    (by omega)
  rw [add_sub_cancel_left, Int.natAbs_natCast] at hg
  have hn := mem_board.mp w.point
  change (tiny (through F c)).card + (crooked (avoids F c)).card +
    saving n W.card (tiny (through F c)).card (available F c n).card g
      (hi (rays F n c)-lo (rays F n c)).natAbs (lo (available F c n)) (hi (available F c n)) ≤ n
  unfold saving
  unfold PairDiscard.spanSaving at hl ha ⊢
  omega

theorem oriented (w : Witness F n c W) (star : PairStar F n c W)
    (cap : W.card ≤ 1+n/2) (right : ReserveGrid.Right F c)
    (hn : n ≤ 299) (checks : StarChecks n) : F.card ≤ szabo n := by
  by_cases cut : W.card ≤ StarNumerics.threshold n
  · exact StarNumerics.small_star w star.high star.many hn cut
  by_contra! big
  let L := rays F n c
  let A := available F c n
  let s := (tiny (through F c)).card
  let g := step A
  let v := (hi L-lo L).natAbs
  let σ := saving n W.card s A.card g v (lo A) (hi A)
  have sub : L ⊆ A := rays_available w
  have many : 2 ≤ A.card := star.leaves.trans (card_le_card sub)
  have cnt : s ≤ A.card := (rays_card w).symm.le.trans (card_le_card sub)
  obtain ⟨hap,hg⟩ := ReducedPairs.common_grid w.good w.inside w.point big many
  have line : Line A g := hap.line
  have hx := lo_mem line.ne
  have hy := hi_mem line.ne
  have xy := card_ge_two.mp many
  have mark : StarLeaves.Marks F n g c (lo A) (hi A) :=
    ⟨hx,line.next hx hy xy,hy⟩
  have hs : s + (crooked (avoids F c)).card + σ ≤ n := discard w star big line
  have direct : (n-1)/4 + (n-1-W.card).choose 2 + σ < TripleEnd.apCost n := by
    by_contra! paid
    exact big.not_ge (StarNumerics.direct_saved w star.high hs paid)
  have hsize : A.card ≤ W.card :=
    card_le_card (show A ⊆ W from fun _ hz => (mem_available.mp hz).2 W w.misses)
  have hc : c ∉ A := fun hz => (mem_avoids.mp w.misses).2 ((mem_available.mp hz).2 W w.misses)
  have limits := line.bounds (show A ⊆ board n from filter_subset ..)
  obtain ⟨hd,hlo,hhi⟩ := leaf_span line star.many (rays_card w).symm sub
  have data : Domain n W.card s A.card g v c (lo A) (hi A) :=
    ⟨w.point,star.high,cap,(star.geometry w big).1,lt_of_not_ge cut,star.many,cnt,hsize,
      (ReducedPairs.leaf_reduction w.good w.inside w.point big many).1,
      hg,limits.1,limits.2.1,xy,line.width,fun h => hc ((line.mem_iff hx).mpr h),
      hd,hlo,hhi,direct⟩
  have ht : (tiny F).card + (crooked (avoids F c)).card + σ ≤ n := by
    rw [star.through_eq]
    exact hs
  exact big.not_ge (StarLeaves.suffice mark w.good w.inside w.point w.misses star.high
    w.lower right ht (checks _ _ _ _ _ _ _ _ data))

/-- The same numerical tests apply after reflecting the witness. -/
theorem star_bound (w : Witness F n c W) (star : PairStar F n c W)
    (cap : W.card ≤ 1+n/2) (hn : n ≤ 299) (checks : StarChecks n) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w star cap hr hn checks
  have wr := PivotInside.reflect_witness w
  have many : 2 ≤ (tiny (reflect n F)).card := by
    have sub : tiny (through (reflect n F) (mirror n c)) ⊆ tiny (reflect n F) :=
      fun _ hs => mem_tiny.mpr ⟨through_sub _ _ (mem_tiny.mp hs).1,(mem_tiny.mp hs).2⟩
    refine le_trans ?_ (card_le_card sub)
    rw [PairFlags.tiny_reflect]
    exact star.many
  have high : 3 ≤ (reflected n W).card := by rw [reflected_card]; exact star.high
  have h := oriented wr (star_of_high wr many high) (by rwa [reflected_card]) hr hn checks
  rwa [reflect_card] at h

/-- The arithmetic on the remaining small triangles covers every
ordered triple, including the placements having positive excess. -/
theorem triangle_test (n : ℕ) : TriangleBridge.Excess n := by
  intro lo hi x y z hx hxy hyz hz _
  cases n with
  | zero => omega
  | succ m =>
    unfold TriangleBridge.correction TriangleBridge.total
    simp only [Nat.add_sub_cancel]
    exact TriangleCheck.checked_of_order (m := m) (by omega) (by omega) hx hxy hyz hz

/-- The second minimum two, reduced wholly to arithmetic. -/
theorem pairCase (lo : 22 ≤ n) (hi : n ≤ 299)
    (stars : StarChecks n) : MiddleBridge.PairCase n := by
  intro G x u D Y w r _ hk cap
  have many : 2 ≤ (tiny G).card := by
    by_contra! low
    have := TwoPairs.three_le_second w r (by omega)
    omega
  rcases PairShape.classify w many with ⟨i,j,k,ht⟩|star
  · exact TriangleBridge.bound w.good w.inside ht lo (triangle_test n)
  exact star_bound w star cap hi stars

/-- In particular Preliminary no longer requires a family-level input. -/
theorem preliminary (lo : 22 ≤ n) (hi : n ≤ 299)
    (stars : StarChecks n) :
    MiddlePartition.Preliminary n :=
  MiddleBridge.preliminary lo (pairCase lo hi stars)

theorem indexed (lo : 22 ≤ n) (hi : n ≤ 299)
    (stars : StarChecks n)
    (triples : MiddleBridge.Triples n) (larger : MiddleBridge.Larger n) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) :=
  MiddleBridge.indexed lo hi (pairCase lo hi stars) triples larger

end
end Conjectures.Erdos272.Middle.PairBridge
