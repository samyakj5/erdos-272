module

public import Conjectures.Erdos272.ReduceSecond

/-! The short-member alternatives at the six conditional pivots on 43 through 47 points.
The finite score comparisons and the triple supply are hypotheses of the last theorem. -/

@[expose] public section
namespace Conjectures.Erdos272.Middle.ConditionalPivots

open Finset
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false

variable {n t a : ℕ} {F E S : Family} {B D X Y U : Block} {c d : ℤ}

/-- The two anchors together with the other terms of short progressions through them. -/
def zone (n : ℕ) (c d : ℤ) (j : ℕ) : Block :=
  insert c (insert d ((board n).filter fun z =>
    ∃ P : Block, P ⊆ board n ∧ AP P ∧ c ∈ P ∧ d ∈ P ∧ P.card ≤ j ∧ z ∈ P))

def allHit (E : Family) (U : Block) : Prop :=
  ∀ Y ∈ E, ∃ z ∈ Y, z ∈ U

def short (F : Family) : Family := F.filter fun X => X.card < 6

/-- A support inside a short row. For U containing the anchors the witness
outside U makes this a progression of at least three terms. -/
def supported (c d : ℤ) (U X : Block) : Prop :=
  ∃ P : Block, P ⊆ X ∧ AP P ∧ c ∈ P ∧ d ∈ P ∧ P.card ≤ 4 ∧ ∃ z ∈ P, z ∉ U

def unpaid (S : Family) (c d : ℤ) (U : Block) : Family :=
  S.filter fun X => ¬ supported c d U X

/-- The containment threshold is seven at either height. -/
structure Setting (n : ℕ) (F E : Family) (c d : ℤ) : Prop where
  good : Good F
  inside : Inside n F
  first : ∀ X ∈ F, X.card < 7 → c ∈ X
  second : ∀ X ∈ F, X.card < 6 → d ∈ X
  exceptional : ∀ Y ∈ E, Y ∈ F ∧ 6 ≤ Y.card ∧ Y.card ≤ 9

theorem ofWitness (h : WorstPoint.Witness F n c B) (k : WorstPoint.Second F c d D)
    (hc : 7 ≤ B.card) (hd : D.card = 6)
    (he : ∀ Y ∈ E, Y ∈ F ∧ 6 ≤ Y.card ∧ Y.card ≤ 9) :
    Setting n F E c d := by
  refine ⟨h.good, h.inside, ?_, ?_, he⟩
  · intro X hx hs
    by_contra miss
    have := h.lower X (mem_avoids.mpr ⟨hx, miss⟩)
    omega
  · intro X hx hs
    by_contra miss
    have := k.lower X (mem_avoids.mpr ⟨hx, miss⟩)
    omega

theorem zone_mono {i j : ℕ} (h : i ≤ j) : zone n c d i ⊆ zone n c d j := by
  intro z hz
  simp only [zone, mem_insert, mem_filter] at hz ⊢
  rcases hz with hzc | hzd | ⟨hb, P, hp, hap, hpc, hpd, hm, hz⟩
  · exact Or.inl hzc
  · exact Or.inr (Or.inl hzd)
  · exact Or.inr (Or.inr ⟨hb, P, hp, hap, hpc, hpd, hm.trans h, hz⟩)

theorem Setting.miss (s : Setting n F E c d) (j : ℕ)
    (h : ¬ allHit E (zone n c d j)) :
    ∃ Y ∈ E, 7 ≤ Y.card ∧ Y.card ≤ 9 ∧ ∀ z ∈ Y, z ∉ zone n c d j := by
  unfold allHit at h
  push Not at h
  obtain ⟨Y, hy, hm⟩ := h
  obtain ⟨hf, _, hb⟩ := s.exceptional Y hy
  refine ⟨Y, hy, ?_, hb, hm⟩
  by_contra! hsmall
  exact hm c (s.first Y hf hsmall) (mem_insert_self ..)

/-- Shared points give short progression supports. A strict size loss is necessary
only in the case of two different five-element rows. -/
theorem Setting.shared (s : Setting n F E c d)
    (hx : X ∈ short F) (hy : Y ∈ short F) (hne : X ≠ Y)
    {z : ℤ} (zx : z ∈ X) (zy : z ∈ Y) (zu : z ∉ U) :
    supported c d U X := by
  obtain ⟨fx, bx⟩ := mem_filter.mp hx
  obtain ⟨fy, by'⟩ := mem_filter.mp hy
  have bound : (X ∩ Y).card ≤ 4 := by
    by_contra! h
    have e₁ : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e₂ : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (e₁.symm.trans e₂)
  exact ⟨X ∩ Y, inter_subset_left, s.good fx fy hne,
    mem_inter.mpr ⟨s.first X fx (by omega), s.first Y fy (by omega)⟩,
    mem_inter.mpr ⟨s.second X fx bx, s.second Y fy by'⟩,
    bound, z, mem_inter.mpr ⟨zx, zy⟩, zu⟩

/-- The private point on a missing witness need not be the exterior point
eventually used for the payment. -/
theorem Setting.nine (s : Setting n F E c d) {j : ℕ}
    (h : ¬ allHit E (zone n c d j)) :
    (unpaid (short F) c d (zone n c d j)).card ≤ 9 := by
  obtain ⟨W, hw, hl, hu, avoids⟩ := s.miss j h
  apply le_trans _ hu
  apply count_cert (fun X : Block => fun z : ℤ => z ∈ X)
  · intro X hx
    obtain ⟨hf, hs⟩ := mem_filter.mp (mem_filter.mp hx).1
    have ne : W ≠ X := by
      intro eq
      subst X
      omega
    exact s.good.meets (s.exceptional W hw).1 hf ne
  · intro X hx Y hy z hz zx zy
    by_contra ne
    exact (mem_filter.mp hx).2
      (s.shared (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne zx zy (avoids z hz))

theorem Setting.last (s : Setting n F E c d)
    (h : ¬ allHit E (zone n c d 4)) : (short F).card ≤ 9 := by
  refine le_trans (card_le_card ?_) (s.nine h)
  intro X hx
  refine mem_filter.mpr ⟨hx, ?_⟩
  rintro ⟨P, sub, ap, pc, pd, size, z, zp, miss⟩
  have pb : P ⊆ board n := sub.trans (s.inside (mem_filter.mp hx).1)
  exact miss (mem_insert_of_mem (mem_insert_of_mem
    (mem_filter.mpr ⟨pb zp, P, pb, ap, pc, pd, size, zp⟩)))

def weight (t : ℕ) (v r : Block → ℕ) (X : Block) : ℕ :=
  84 - (4 * v X + t * r X)

theorem firstReserve {v r : Block → ℕ} (ht : t = 9 ∨ t = 11)
    (hs : S.card ≤ n + 7) (ha : (S.filter AP).card ≤ a)
    (hv : ∀ X ∈ S, ¬ AP X → 1 ≤ v X ∧ 1 ≤ r X) :
    ∑ X ∈ S, weight t v r X ≤ (n + 7) * (80 - t) + a * (4 + t) := by
  have point (X : Block) (hx : X ∈ S) :
      weight t v r X ≤ (80 - t) + (if AP X then 4 + t else 0) := by
    unfold weight
    by_cases reg : AP X
    · rw [ite_eq_left reg]
      omega
    rw [ite_eq_right reg]
    obtain ⟨h₁, h₂⟩ := hv X hx reg
    rcases ht with rfl | rfl <;> omega
  have total := sum_le_sum point
  rw [sum_add_distrib, ← sum_filter] at total
  simp only [sum_const, smul_eq_mul] at total
  exact total.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ ha))

/-- Pull the basic prices and upper prices back to the actual short rows.
An internal row can take its exact payment in both columns. For an unsupported
exterior row use its chosen exterior point. The last line is the top-nine
inequality on the price increases before the possible two-unit correction. -/
def Tariff (S : Family) (c d : ℤ) (U : Block) (w : Block → ℕ) (δ R : ℕ) : Prop :=
  ∃ base upper : Block → ℕ,
    (∀ X ∈ S, supported c d U X → w X ≤ base X) ∧
    (∀ X ∈ S, ¬ supported c d U X → w X ≤ upper X + δ) ∧
    ∀ Q ⊆ S, Q.card ≤ 9 →
       (∑ X ∈ S, base X) + (∑ X ∈ Q, (upper X - base X)) ≤ R

theorem tariffBound {w : Block → ℕ} {δ R : ℕ}
    (p : Tariff S c d U w δ R) (small : (unpaid S c d U).card ≤ 9) :
    ∑ X ∈ S, w X ≤ R + 9 * δ := by
  obtain ⟨base, upper, main, extra, top⟩ := p
  have point (X : Block) (hx : X ∈ S) :
      w X ≤ base X + (if ¬ supported c d U X then (upper X - base X) + δ else 0) := by
    by_cases h : supported c d U X
    · rw [ite_eq_right (not_not.mpr h)]
      exact (main X hx h).trans (Nat.le_add_right ..)
    rw [ite_eq_left h]
    have := extra X hx h
    omega
  have total := sum_le_sum point
  rw [sum_add_distrib, ← sum_filter, sum_add_distrib] at total
  simp only [sum_const, smul_eq_mul] at total
  have cap := top (unpaid S c d U) (filter_subset ..) small
  have err := Nat.mul_le_mul_right δ small
  unfold unpaid at cap err
  omega

theorem finalReserve {v r : Block → ℕ} (h : S.card ≤ 9) :
    ∑ X ∈ S, weight t v r X ≤ 756 := by
  have p (X : Block) (_ : X ∈ S) : weight t v r X ≤ 84 := Nat.sub_le ..
  have total := sum_le_sum p
  simp only [sum_const, smul_eq_mul] at total
  omega

/-- The six supplementary pivot comparisons. The integer score is the regular
grid score plus the positive exceptional weights. The threshold is the available
quarter budget before subtracting the short reserve, with the separate six-set
debit only at t = 11. The two conditional reserves below are the uncorrected
tables. Six-set exceptions at t = 9 cannot witness a miss by Setting.miss. -/
theorem supplemental {v r : Block → ℕ} {R₂ R₃ : ℕ} {score need : ℤ}
    (s : Setting n F E c d) (ht : t = 9 ∨ t = 11)
    (hs : (short F).card ≤ n + 7) (ha : ((short F).filter AP).card ≤ a)
    (hv : ∀ X ∈ short F, ¬ AP X → 1 ≤ v X ∧ 1 ≤ r X)
    (p₂ : ¬ allHit E (zone n c d 2) →
      Tariff (short F) c d (zone n c d 2) (weight t v r) (11 - t) R₂)
    (p₃ : ¬ allHit E (zone n c d 3) →
      Tariff (short F) c d (zone n c d 3) (weight t v r) (11 - t) R₃)
    (supply : szabo n < F.card →
      need ≤ score + ((∑ X ∈ short F, weight t v r X : ℕ) : ℤ))
    (test₂ : allHit E (zone n c d 2) →
      score + (((n + 7) * (80 - t) + a * (4 + t) : ℕ) : ℤ) < need)
    (test₃ : allHit E (zone n c d 3) →
      score + ((R₂ + (if t = 9 then 18 else 0) : ℕ) : ℤ) < need)
    (test₄ : allHit E (zone n c d 4) →
      score + ((R₃ + (if t = 9 then 18 else 0) : ℕ) : ℤ) < need)
    (testFree : score + 756 < need) : F.card ≤ szabo n := by
  by_contra! bad
  have req := supply bad
  have correction : 9 * (11 - t) = (if t = 9 then 18 else 0) := by
    rcases ht with rfl | rfl <;> decide
  by_cases h₂ : allHit E (zone n c d 2)
  · have bound := firstReserve ht hs ha hv
    have test := test₂ h₂
    omega
  by_cases h₃ : allHit E (zone n c d 3)
  · have bound := tariffBound (p₂ h₂) (s.nine h₂)
    rw [correction] at bound
    have test := test₃ h₃
    omega
  by_cases h₄ : allHit E (zone n c d 4)
  · have bound := tariffBound (p₃ h₃) (s.nine h₃)
    rw [correction] at bound
    have test := test₄ h₄
    omega
  have bound := finalReserve (t := t) (v := v) (r := r) (s.last h₄)
  omega

end
end Conjectures.Erdos272.Middle.ConditionalPivots
