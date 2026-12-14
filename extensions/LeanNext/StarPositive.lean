module

public import LeanNext.StarSaturated
public import LeanNext.StarNegative

/-!
paper/tex/pairs.tex, Proposition pairs-pre, the two flags at lines
657–675. After orienting a counterexample on 100 through 299, the
negative flag is impossible. The remaining positive prices use the
whole common grid and its simplified credit. If the grid fills the
smallest avoider, that avoider itself fixes the pivot.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarPositive
open Finset WorstPoint PairShape ReserveGrid PairAggregate PairBlockers PairPivot StarLeaves
open scoped Classical BigOperators
noncomputable section

variable {n m g : ℕ} {c x y P : ℤ} {F : Family} {W : Block} {B : Finset ℕ}

/-- The geometric data retained from an actual family. -/
structure Data (F : Family) (n m g : ℕ) (c x y : ℤ) : Prop where
  grid : StarSaturated.Canonical n m g c x y
  marks : Marks F n g c x y
  saved : (tiny F).card + (crooked (avoids F c)).card + StarSaturated.credit m g x y ≤ n
  full : StarSaturated.lengthOn g x y = m →
    ∃ S ∈ avoids (regular F) c, lo S = x ∧ step S = g

/-- The centre may already have been reflected. The conclusion still
retains that centre, the actual least size, and a member realizing the
entire progression in the equality case. -/
theorem oriented_star_data (w : Witness F n c W) (star : PairStar F n c W)
    (cap : W.card ≤ 1+n/2) (hn : n ≤ 299) (big : szabo n < F.card) :
    ∃ g : ℕ, ∃ x y : ℤ, Data F n W.card g c x y := by
  have ht : StarNumerics.threshold n < W.card := by
    by_contra! low
    exact big.not_ge (StarNumerics.small_star w star.high star.many hn low)
  let L := rays F n c
  let A := available F c n
  let s := (tiny (through F c)).card
  let g := step A
  let v := (hi L-lo L).natAbs
  let σ := PairBridge.saving n W.card s A.card g v (lo A) (hi A)
  have sub : L ⊆ A := rays_available w
  have many : 2 ≤ A.card := star.leaves.trans (card_le_card sub)
  have cnt : s ≤ A.card := (rays_card w).symm.le.trans (card_le_card sub)
  obtain ⟨hap,hg⟩ := ReducedPairs.common_grid w.good w.inside w.point big many
  have line : Line A g := hap.line
  have hx := lo_mem line.ne
  have hy := hi_mem line.ne
  have xy := card_ge_two.mp many
  have hs : s + (crooked (avoids F c)).card + σ ≤ n :=
    PairBridge.discard w star big line
  have direct : (n-1)/4 + (n-1-W.card).choose 2 + σ < TripleEnd.apCost n := by
    by_contra! paid
    exact big.not_ge (StarNumerics.direct_saved w star.high hs paid)
  have hsub : A ⊆ W := fun _ hz => (mem_available.mp hz).2 W w.misses
  have hc : c ∉ A := fun hz => (mem_avoids.mp w.misses).2 (hsub hz)
  have limits := line.bounds (show A ⊆ board n from filter_subset ..)
  obtain ⟨hd,hlo,hhi⟩ := PairBridge.leaf_span line star.many (rays_card w).symm sub
  have d : PairBridge.Domain n W.card s A.card g v c (lo A) (hi A) :=
    ⟨w.point,star.high,cap,(star.geometry w big).1,ht,star.many,cnt,card_le_card hsub,
      (ReducedPairs.leaf_reduction w.good w.inside w.point big many).1,
      hg,limits.1,limits.2.1,xy,line.width,fun h => hc ((line.mem_iff hx).mpr h),
      hd,hlo,hhi,direct⟩
  refine ⟨g,lo A,hi A,StarSaturated.canonical d,⟨hx,line.next hx hy xy,hy⟩,?_,?_⟩
  · rw [star.through_eq, ← StarSaturated.margin_eq d]
    exact (Nat.add_le_add_left (StarSaturated.margin_le d) _).trans hs
  intro full
  have hw : A = W := eq_of_subset_of_card_le hsub ((StarSaturated.length_eq d).symm.trans full).ge
  have ha : A ∈ avoids F c := by rw [hw]; exact w.misses
  have high : 3 ≤ A.card := by rw [hw]; exact star.high
  exact ⟨A,mem_avoids.mpr ⟨mem_regular.mpr ⟨(mem_avoids.mp ha).1,hap,high⟩,hc⟩,rfl,rfl⟩

/-- A purely numerical record for the positive flag. -/
structure Record (n m g : ℕ) (c x y P : ℤ) (B : Finset ℕ) : Prop where
  grid : StarSaturated.Canonical n m g c x y
  pos : 1 ≤ P
  top : P ≤ (n:ℤ)-c-m+1
  bound : c+P ≤ x
  blockers : ListOK n m g c x y (c+P) B
  full : StarSaturated.lengthOn g x y = m →
    c+P = x ∧ ((g:ℤ) ∣ x-c ∨ Blocked B g)

/-- The numerical conclusion permits a separate multiplier at every record. -/
def Paid (n m g : ℕ) (c x y P : ℤ) (B : Finset ℕ) : Prop :=
  ∃ u : ℕ, 100 ≤ u ∧ ∃ cap : ℕ → ℤ,
    (∀ d ∈ live n B, MarkedStep n m g d u c x y P B (cap d)) ∧
    markedOverhead n m g u c x y (c+P) B + (∑ d ∈ live n B, cap d) <
      target n m u (StarSaturated.credit m g x y)

def Table (n : ℕ) : Prop :=
  ∀ m g : ℕ, ∀ c x y P : ℤ, ∀ B, Record n m g c x y P B → Paid n m g c x y P B

theorem extract (w : Witness F n c W) (star : PairStar F n c W)
    (data : Data F n W.card g c x y) (hr : Right F c)
    (ha : ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty)
    (big : szabo n < F.card) :
    ∃ P B, Record n W.card g c x y P B ∧ ¬ Paid n W.card g c x y P B := by
  obtain ⟨d,hd,hv⟩ := ha
  obtain ⟨P,hp⟩ := choose_pivot w.good w.inside w.lower hr hd hv
  have starts : Starts F c (c+P) := fun _ hs => (hp.common (avoids_sub _ _ hs)).1
  obtain ⟨T,hT,he⟩ := hp.attained
  have hx : c+P ≤ x := he ▸ lo_le ((mem_available.mp data.marks.first).2 T
    (mem_avoids.mpr ⟨regular_sub _ (mem_avoids.mp hT).1,(mem_avoids.mp hT).2⟩))
  have high := star.high
  have ho := witnessed F c (limit n W.card)
  have ht := candidate F c (limit n W.card)
  have ok := list_ok data.marks w.inside w.lower starts ho ht
  refine ⟨P,_,⟨data.grid,hp.pos,hp.top,hx,ok,?_⟩,?_⟩
  · intro full
    obtain ⟨S,hS,hlo,hg⟩ := data.full full
    refine ⟨le_antisymm hx (hlo ▸ starts S hS),?_⟩
    by_cases aligned : Aligned F c g
    · left
      rw [← hlo]
      exact aligned S (mem_byStep.mpr ⟨(mem_avoids.mp hS).1,hg⟩)
    exact .inr (unaligned_blocked w.good w.inside w.lower (by omega) aligned)
  rintro ⟨u,hu,cap,hcap,hcost⟩
  have liveOK := live_aligned w.good w.inside w.lower (by omega)
  obtain ⟨K,hk,hK⟩ := sum_steps data.marks w.good w.inside w.point w.lower hr hp liveOK hu hcap
  have fixed := fixed_le data.marks w.good w.inside w.point w.lower (by omega) starts ho u
  exact big.not_ge (budget_suffices w.good w.inside w.point ho hk w.misses data.saved hu
    ((hK.trans (add_le_add fixed le_rfl)).trans_lt hcost))

/-- Every counterexample in the indicated range, in the chosen
orientation, produces a failed positive test on that board. -/
theorem defect (w : Witness F n c W) (star : PairStar F n c W)
    (cap : W.card ≤ 1+n/2) (hr : Right F c)
    (lower : 100 ≤ n) (upper : n ≤ 299) (big : szabo n < F.card) :
    ∃ g : ℕ, ∃ x y P : ℤ, ∃ B, Record n W.card g c x y P B ∧ ¬ Paid n W.card g c x y P B := by
  have ha : ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty := by
    by_contra hn
    exact big.not_ge (StarNegative.negative w star.high star.many lower upper hn)
  obtain ⟨g,x,y,data⟩ := oriented_star_data w star cap upper big
  exact ⟨g,x,y,extract w star data hr ha big⟩

theorem oriented (w : Witness F n c W) (star : PairStar F n c W)
    (cap : W.card ≤ 1+n/2) (hr : Right F c)
    (lower : 100 ≤ n) (upper : n ≤ 299) (test : Table n) : F.card ≤ szabo n := by
  by_contra! big
  obtain ⟨g,x,y,P,B,record,bad⟩ := defect w star cap hr lower upper big
  exact bad (test _ g c x y P B record)

theorem star_bound (w : Witness F n c W) (star : PairStar F n c W)
    (cap : W.card ≤ 1+n/2) (lower : 100 ≤ n) (upper : n ≤ 299) (test : Table n) :
    F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w star cap hr lower upper test
  have wr := PivotInside.reflect_witness w
  have many : 2 ≤ (tiny (reflect n F)).card := by
    have sub : tiny (through (reflect n F) (mirror n c)) ⊆ tiny (reflect n F) :=
      fun _ hs => mem_tiny.mpr ⟨through_sub _ _ (mem_tiny.mp hs).1,(mem_tiny.mp hs).2⟩
    refine le_trans ?_ (card_le_card sub)
    rw [PairFlags.tiny_reflect]
    exact star.many
  have high : 3 ≤ (reflected n W).card := by rw [reflected_card]; exact star.high
  have h := oriented wr (star_of_high wr many high) (by rwa [reflected_card]) hr lower upper test
  rwa [reflect_card] at h

/-- No negative test on any board in this range. -/
theorem pairCase (lower : 100 ≤ n) (upper : n ≤ 299) (test : Table n) :
    MiddleBridge.PairCase n := by
  intro G x u D Y w r _ hk cap
  have many : 2 ≤ (tiny G).card := by
    by_contra! low
    have := TwoPairs.three_le_second w r (by omega)
    omega
  rcases PairShape.classify w many with ⟨i,j,k,ht⟩|star
  · exact TriangleBridge.bound w.good w.inside ht (by omega) (PairBridge.triangle_test n)
  exact star_bound w star cap lower upper test

/-- Join the two board ranges without requiring both tables. -/
def Residual (n : ℕ) : Prop := if n < 100 then StarSaturated.Table n else Table n

theorem pairs (lo : 22 ≤ n) (hi : n ≤ 299) (test : Residual n) :
    MiddleBridge.PairCase n := by
  unfold Residual at test
  split at test
  · exact StarSaturated.pairCase lo hi test
  exact pairCase (by omega) hi test

theorem preliminary (lo : 22 ≤ n) (hi : n ≤ 299) (test : Residual n) :
    MiddlePartition.Preliminary n :=
  MiddleBridge.preliminary lo (pairs lo hi test)

theorem indexed (lo : 22 ≤ n) (hi : n ≤ 299)
    (test : Residual n) (triples : MiddleBridge.Triples n) (larger : MiddleBridge.Larger n) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) :=
  MiddleBridge.indexed lo hi (pairs lo hi test) triples larger

end
end Conjectures.Erdos272.Middle.StarPositive
