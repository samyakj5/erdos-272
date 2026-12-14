module

public import LeanNext.PairBridge

/-!
paper/tex/pairs.tex, Proposition pairs-pre, the star calculation at
lines 599–675. One may test just the leaf set equal to the entire
common progression. This is a comparison of numerical bounds, without
adjoining any new pairs to the family.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarSaturated
open Finset PairBridge
open scoped Classical BigOperators
noncomputable section

variable {n m s a g v σ τ : ℕ} {c x y : ℤ}

theorem target_mono (h : σ ≤ τ) (n m u : ℕ) :
    PairAggregate.target n m u σ ≤ PairAggregate.target n m u τ := by
  unfold PairAggregate.target
  exact add_le_add (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg u)) le_rfl

/-- The same prices and step caps work for any larger saving. -/
theorem checks_mono (h : σ ≤ τ) (test : StarLeaves.Checks n m g σ c x y) :
    StarLeaves.Checks n m g τ c x y := by
  constructor
  · intro P hp ht hx B hb
    obtain ⟨u,hu,cap,hcap,hcost⟩ := test.positive P hp ht hx B hb
    exact ⟨u,hu,cap,hcap,hcost.trans_le (target_mono h n m u)⟩
  · intro B hne hb
    obtain ⟨u,hu,cap,hcap,hcost⟩ := test.negative B hne hb
    exact ⟨u,hu,cap,hcap,hcost.trans_le (target_mono h n m u)⟩

def lengthOn (g : ℕ) (x y : ℤ) : ℕ := (y-x).natAbs / g + 1

theorem width (d : Domain n m s a g v c x y) : (y-x).natAbs = g*(a-1) := by
  have ha := d.pairs.trans d.count
  have h : y-x = ((g*(a-1) : ℕ) : ℤ) := by
    rw [d.span, Nat.cast_mul, Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one, mul_comm]
  rw [h, Int.natAbs_natCast]

theorem length_eq (d : Domain n m s a g v c x y) : lengthOn g x y = a := by
  have hp := d.positive
  have ha := d.pairs.trans d.count
  rw [lengthOn, width d, Nat.mul_div_cancel_left _ (show 0 < g by omega)]
  omega

def margin (n m g : ℕ) (x y : ℤ) : ℕ :=
  saving n m (lengthOn g x y) (lengthOn g x y) g (y-x).natAbs x y

abbrev Canonical (n m g : ℕ) (c x y : ℤ) : Prop :=
  Domain n m (lengthOn g x y) (lengthOn g x y) g (y-x).natAbs c x y

/-- The full-set span bound is retained for every subset of leaves,
and replacing s by a can only decrease both other savings. -/
theorem margin_le (d : Domain n m s a g v c x y) :
    margin n m g x y ≤ saving n m s a g v x y := by
  rw [margin, length_eq d]
  unfold saving
  exact max_le_max (max_le (le_max_right _ _) (le_max_right _ _))
    (max_le_max (Nat.sub_le_sub_left d.count _)
      (Nat.sub_le_sub_right (Nat.sub_le_sub_left d.count _) _))

theorem canonical (d : Domain n m s a g v c x y) : Canonical n m g c x y := by
  have cut := lt_of_le_of_lt (Nat.add_le_add_left (margin_le d)
    ((n-1)/4 + (n-1-m).choose 2)) d.direct
  unfold Canonical
  unfold margin at cut
  rw [length_eq d] at cut ⊢
  refine ⟨d.point,d.high,d.restricted,d.short,d.threshold,d.pairs.trans d.count,
    le_rfl,d.minimum,d.sparse,d.positive,d.first,d.last,d.order,d.span,d.center,
    ?_,(width d).ge,le_rfl,cut⟩
  rw [width d]
  exact dvd_mul_right _ _

/-- The exception cost is monotone along nonzero multiples. -/
theorem cost_le_of_dvd (hd : g ∣ v) (hv : v ≠ 0) :
    PairRay.exceptionCost g ≤ PairRay.exceptionCost v := by
  have sub : g.divisors ⊆ v.divisors := by
    intro i hi
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hi).1 hd, hv⟩
  unfold PairRay.exceptionCost
  exact sum_le_sum_of_subset sub

theorem penalty (d : Domain n m s a g v c x y) :
    PairRay.exceptionCost g ≤ PairDiscard.spanPenalty a (y-x).natAbs := by
  have ha := d.pairs.trans d.count
  have hu : g ≤ (y-x).natAbs / (a-1) :=
    (Nat.le_div_iff_mul_le (show 0 < a-1 by omega)).mpr (width d).ge
  apply le_min
  · exact cost_le_of_dvd (canonical d).leafGrid (by have := d.order; omega)
  exact Finset.le_sup (s := Icc 2 ((y-x).natAbs / (a-1))) (f := PairRay.exceptionCost)
    (mem_Icc.mpr ⟨d.positive,hu⟩)

def credit (m g : ℕ) (x y : ℤ) : ℕ :=
  max 1 (m+1-lengthOn g x y-PairRay.exceptionCost g)

/-- On the allowed height range the common-step estimate entirely
subsumes the two endpoint and closest-pair refinements. -/
theorem margin_eq (d : Domain n m s a g v c x y) :
    margin n m g x y = credit m g x y := by
  have hh := d.restricted
  have hm := d.high
  have ha := d.pairs.trans d.count
  have hp := penalty d
  have hcut : ¬ n + 3 ≤ 2 * m := by omega
  rw [margin, credit, length_eq d, saving]
  simp only [max_self, PairDiscard.spanSaving, PairDiscard.saving,
    PairDiscard.heightCap, ite_eq_right hcut]
  omega

/-- An explicitly bounded table. Neither the number nor the span of
the actual leaves is an index. The divisors refer to the width of the
common progression. -/
def Table (n : ℕ) : Prop :=
  ∀ m ∈ Icc 3 (1+n/2), ∀ c ∈ board n, ∀ x ∈ board n, ∀ y ∈ Ioc x (n:ℤ),
    ∀ g ∈ (y-x).natAbs.divisors, Canonical n m g c x y →
      StarLeaves.Checks n m g (credit m g x y) c x y

theorem starChecks (test : Table n) : StarChecks n := by
  intro m s a g v c x y d
  have hx : x ∈ board n := mem_board.mpr ⟨d.first,d.order.le.trans d.last⟩
  have hg : g ∈ (y-x).natAbs.divisors := by
    refine Nat.mem_divisors.mpr ⟨(canonical d).leafGrid,?_⟩
    have := d.order
    omega
  exact checks_mono ((margin_eq d).ge.trans (margin_le d))
    (test m (mem_Icc.mpr ⟨d.high,d.restricted⟩) c d.point x hx
      y (mem_Ioc.mpr ⟨d.order,d.last⟩) g hg (canonical d))

theorem exact_table : Table n ↔ StarChecks n := by
  refine ⟨starChecks, ?_⟩
  intro test m _ c _ x _ y _ g _ d
  rw [← margin_eq d]
  exact test m _ _ g _ c x y d

theorem pairCase (lo : 22 ≤ n) (hi : n ≤ 299)
    (test : Table n) : MiddleBridge.PairCase n :=
  PairBridge.pairCase lo hi (starChecks test)

theorem preliminary (lo : 22 ≤ n) (hi : n ≤ 299)
    (test : Table n) : MiddlePartition.Preliminary n :=
  PairBridge.preliminary lo hi (starChecks test)

theorem indexed (lo : 22 ≤ n) (hi : n ≤ 299)
    (test : Table n) (triples : MiddleBridge.Triples n) (larger : MiddleBridge.Larger n) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) :=
  PairBridge.indexed lo hi (starChecks test) triples larger

end
end Conjectures.Erdos272.Middle.StarSaturated
