module

public import Conjectures.Erdos272.TripleSupply

/-! The grid inequality (lg:grid) in large.tex. The local recurrence and
geometric overlap estimates are inputs. This file proves the two supply
deductions, the ordinary-grid rounding, and the final weighted comparison. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GridCharge
open Finset TriplePrice
open scoped Classical BigOperators
noncomputable section

/-- A triple is assigned to its first charging grid. -/
def fresh (I : Finset ℕ) (A : ℕ → Family) (b : ℕ) : Family :=
  A b \ ((I.filter fun j => j < b).biUnion A)

theorem fresh_disjoint (I : Finset ℕ) (A : ℕ → Family) :
    Set.PairwiseDisjoint (↑I : Set ℕ) (fresh I A) := by
  intro b hb d hd hne
  apply disjoint_left.mpr
  intro X hx hy
  obtain ⟨hxb,hb'⟩ := mem_sdiff.mp hx
  obtain ⟨hxd,hd'⟩ := mem_sdiff.mp hy
  rcases lt_or_gt_of_ne hne with h | h
  · exact hd' (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩,hxb⟩)
  exact hb' (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,h⟩,hxd⟩)

/-- Earlier overlaps split according to whether the earlier grid is
ordinary. For a positive step set this puts each pair in exactly one sum. -/
def overlap (I : Finset ℕ) (A : ℕ → Family) (p : ℕ → Prop) (b : ℕ) : ℕ :=
  ∑ j ∈ I.filter (fun j => j < b), if p j then (A b ∩ A j).card else 0

theorem charge_once (I : Finset ℕ) (A : ℕ → Family) (b : ℕ) :
    (A b).card ≤ (fresh I A b).card + (overlap I A (· = 1) b +
      overlap I A (· ≠ 1) b) := by
  let J := I.filter fun j => j < b
  let E := fun j => A b ∩ A j
  have sub : A b ⊆ fresh I A b ∪ J.biUnion E := by
    intro X hX
    by_cases ht : X ∈ J.biUnion A
    · obtain ⟨j,hj,hjX⟩ := mem_biUnion.mp ht
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hX,hjX⟩⟩))
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hX,ht⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ?_
  unfold overlap
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hj : j = 1 <;> simp [E,hj]

variable {n : ℕ} {F : Family}

/-- Disjoint triple sets on the grids and the private triples in *all*
rows fit together, also after restricting to triples through a mark. -/
theorem pack_disjoint (hf : Good F) (hb : Inside n F)
    (I : Finset ℕ) (rows A : ℕ → Family)
    (sub : ∀ b ∈ I, rows b ⊆ F) (reg : ∀ b ∈ I, ∀ X ∈ rows b, AP X)
    (dis : Set.PairwiseDisjoint (↑I : Set ℕ) A)
    (p : Block → Prop) [DecidablePred p]
    (use : ∀ b ∈ I, ∀ X ∈ A b, X ∈ covered (rows b) ∧ p X) :
    (∑ b ∈ I, (A b).card) + (∑ X ∈ F, ((privateSet X).filter p).card) ≤
      ((pool (board n)).filter p).card := by
  let W := fun X => (privateSet X).filter p
  have pair : Set.PairwiseDisjoint (↑F : Set Block) W := by
    intro X hx Y hy hne
    apply disjoint_left.mpr
    intro Z hz hzy
    exact hne (TriplePrice.unique hf hx hy (mem_filter.mp hz).1
      (mem_private.mp (mem_filter.mp hzy).1).1)
  have sep : Disjoint (I.biUnion A) (F.biUnion W) := by
    apply disjoint_left.mpr
    intro Z hz hw
    obtain ⟨b,hb',hzb⟩ := mem_biUnion.mp hz
    obtain ⟨X,hx,hzx⟩ := mem_biUnion.mp hw
    obtain ⟨Y,hy,hzy⟩ := mem_biUnion.mp (use b hb' Z hzb).1
    have hpriv := (mem_filter.mp hzx).1
    have e := TriplePrice.unique hf hx (sub b hb' hy) hpriv (mem_pool.mp hzy).1
    exact (mem_private.mp hpriv).2.2 ⟨X,Subset.rfl,e.symm ▸ reg b hb' Y hy,
      (mem_private.mp hpriv).1⟩
  change (∑ b ∈ I, (A b).card) + (∑ X ∈ F, (W X).card) ≤ _
  rw [← card_biUnion dis, ← card_biUnion pair, ← card_union_of_disjoint sep]
  apply card_le_card
  intro Z hz
  rcases mem_union.mp hz with h | h
  · obtain ⟨b,hb',hzb⟩ := mem_biUnion.mp h
    obtain ⟨hcov,hp⟩ := use b hb' Z hzb
    obtain ⟨X,hx,hzx⟩ := mem_biUnion.mp hcov
    obtain ⟨hs,h3,hna⟩ := mem_pool.mp hzx
    exact mem_filter.mpr ⟨mem_pool.mpr ⟨hs.trans (hb (sub b hb' hx)),h3,hna⟩,hp⟩
  obtain ⟨X,hx,hzx⟩ := mem_biUnion.mp h
  obtain ⟨hp,ht⟩ := mem_filter.mp hzx
  exact mem_filter.mpr ⟨private_subset hp (hb hx),ht⟩

/-- a / d represents the ordinary overlap coefficient. The tag is the
board gcd of the offsets in the intended application. Only its uniqueness
is required. The prime set may be replaced by any selection with the
specified overlap bounds. -/
structure Data where
  steps : Finset ℕ
  primes : Finset ℕ
  rows : ℕ → Family
  tag : Block → ℕ
  a : ℕ
  d : ℕ
  O : ℕ
  G : ℕ → ℕ

def Data.full (D : Data) (b : ℕ) : Family :=
  if b = 1 ∨ b ∈ D.primes then covered (D.rows b) else ∅

def Data.root (D : Data) (c : ℤ) (b : ℕ) : Family :=
  (covered (D.rows b)).filter fun X => c ∈ X ∧ D.tag X = b

def mark (c : ℤ) (A : Family) : Family := A.filter fun X => c ∈ X

def Data.disc (D : Data) : ℕ := D.a * (D.full 1).card / D.d

/-- The last field is a scaled strict comparison against G_b+1, exactly
the test for the rounded maximum. Keeping the discount on the left
prevents unsigned subtraction when the ordinary coefficient exceeds one. -/
structure Valid (D : Data) (F : Family) (c : ℤ) (Q V T : ℕ) : Prop where
  one : 1 ∈ D.steps
  sub : ∀ b ∈ D.steps, D.rows b ⊆ F
  reg : ∀ b ∈ D.steps, ∀ X ∈ D.rows b, AP X
  ord : (∑ b ∈ D.steps, overlap D.steps D.full (· = 1) b) ≤ D.disc
  other : (∑ b ∈ D.steps, overlap D.steps D.full (· ≠ 1) b) ≤ D.O
  step : ∀ b ∈ D.steps,
    D.d * (Q * (D.rows b).card) + V * (if b = 1 then D.a * (D.full 1).card else 0) <
    D.d * (D.G b + V * (D.full b).card + T * (D.root c b).card + 1)

variable {D : Data} {c : ℤ} {Q V T : ℕ}

theorem Valid.round (h : Valid D F c Q V T) {b : ℕ} (hb : b ∈ D.steps) :
    Q * (D.rows b).card + V * (if b = 1 then D.disc else 0) ≤
    D.G b + V * (D.full b).card + T * (D.root c b).card := by
  have he : D.d * (if b = 1 then D.disc else 0) ≤
      (if b = 1 then D.a * (D.full 1).card else 0) := by
    by_cases h1 : b = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      exact Nat.mul_div_le _ _
    rw [ite_eq_right h1, ite_eq_right h1, Nat.mul_zero]
  have hlt := lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left V he) _) (h.step b hb)
  rw [Nat.mul_left_comm V D.d, ← Nat.mul_add] at hlt
  by_contra! hbad
  exact (not_le_of_gt hlt) (Nat.mul_le_mul_left D.d hbad)

theorem Valid.full_budget (h : Valid D F c Q V T) (hf : Good F) (hb : Inside n F) :
    (∑ b ∈ D.steps, (D.full b).card) + (∑ X ∈ F, (privateSet X).card) ≤
    (pool (board n)).card + D.disc + D.O := by
  have pack := pack_disjoint hf hb D.steps D.rows (fresh D.steps D.full)
    h.sub h.reg (fresh_disjoint ..) (fun _ => True) (by
      intro b _ X hx
      have ha : X ∈ D.full b := (mem_sdiff.mp hx).1
      unfold Data.full at ha
      split at ha
      · exact ⟨ha,trivial⟩
      simp at ha)
  simp at pack
  have hp := sum_le_sum (s := D.steps) fun b _ => charge_once D.steps D.full b
  rw [sum_add_distrib, sum_add_distrib] at hp
  have ho := h.ord
  have hh := h.other
  omega

theorem Valid.root_budget (h : Valid D F c Q V T) (hf : Good F) (hb : Inside n F) :
    (∑ b ∈ D.steps, (D.root c b).card) + (∑ X ∈ F, (mark c (privateSet X)).card) ≤
    (mark c (pool (board n))).card := by
  refine pack_disjoint hf hb D.steps D.rows (D.root c) h.sub h.reg ?_ (fun X => c ∈ X) ?_
  · intro b _ j _ hne
    apply disjoint_left.mpr
    intro X hx hy
    exact hne ((mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2)
  intro b _ X hx
  exact ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩

private theorem scale_sum {ι : Type} (A : Finset ι) (a : ℕ) (f : ι → ℕ) :
    (∑ X ∈ A, a * f X) = a * ∑ X ∈ A, f X := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert X A hx ih =>
    rw [sum_insert hx, sum_insert hx, ih, Nat.mul_add]

/-- lg:grid for arbitrary nonnegative integer weights. The two triple
supplies are cardinalities on the actual board, so the marked supply
automatically uses the nearer endpoint even before reflection. -/
theorem grid (hf : Good F) (hb : Inside n F) (h : Valid D F c Q V T) :
    Q * (∑ b ∈ D.steps, (D.rows b).card) + V * (∑ X ∈ F, (privateSet X).card) +
      T * (∑ X ∈ F, (mark c (privateSet X)).card) ≤
    V * ((pool (board n)).card + D.O) + T * (mark c (pool (board n))).card +
      ∑ b ∈ D.steps, D.G b := by
  have hg := sum_le_sum (s := D.steps) fun b hb' => h.round hb'
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    scale_sum, scale_sum, scale_sum, scale_sum] at hg
  have hd : D.disc ≤ ∑ b ∈ D.steps, if b = 1 then D.disc else 0 := by
    have sub : ({1} : Finset ℕ) ⊆ D.steps := singleton_subset_iff.mpr h.one
    simpa using sum_le_sum_of_subset (f := fun b => if b = 1 then D.disc else 0) sub
  have discount := Nat.mul_le_mul_left V hd
  have hv := Nat.mul_le_mul_left V (h.full_budget hf hb)
  have ht := Nat.mul_le_mul_left T (h.root_budget hf hb)
  simp only [Nat.mul_add] at hv ht ⊢
  omega

/-- E₂ for sets below length five, including the four exceptional
placements and the savings on the two crooked anchor-only sets. -/
def reserve (n q t : ℕ) : ℕ :=
  (n - 5) * (3 * (q - 1) - t) + 21 * q + 4 * (3 + t) - 2 * (6 + t)

def unpaid (c : ℤ) (q t : ℕ) (X : Block) : ℕ :=
  3 * q - (3 * (privateSet X).card + t * (mark c (privateSet X)).card)

/-- The final comparison lg:castle-gap. The two parameter choices
are (q,t)=(55,49) and (45,39). The hypotheses for the exceptional
lists are consolidated into the finite excess sum on the uncounted
members. The overlap bound and both fees remain explicit. -/
theorem castle {q t E₀ E₁ B : ℕ} (hf : Good F) (hb : Inside n F)
    (h : Valid D F c (3*q) 3 t)
    (fees : (∑ X ∈ F \ D.steps.biUnion D.rows, unpaid c q t X) ≤
      E₀ + E₁ + reserve n q t)
    (gap : E₀ + E₁ + reserve n q t + 3 * ((pool (board n)).card + D.O) +
      t * (mark c (pool (board n))).card + (∑ b ∈ D.steps, D.G b) <
      3 * q * (B + 1)) :
    F.card ≤ B := by
  let A := D.steps.biUnion D.rows
  let L := F \ A
  have sub : A ⊆ F := by
    intro X hx
    obtain ⟨b,hb',hX⟩ := mem_biUnion.mp hx
    exact h.sub b hb' hX
  have low : 3 * q * L.card ≤ 3 * (∑ X ∈ L, (privateSet X).card) +
      t * (∑ X ∈ L, (mark c (privateSet X)).card) + ∑ X ∈ L, unpaid c q t X := by
    rw [← scale_sum, ← scale_sum, ← sum_add_distrib, ← sum_add_distrib,
      Nat.mul_comm (3 * q), ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro X _
    unfold unpaid
    omega
  have hl : L ⊆ F := sdiff_subset
  have hv := Nat.mul_le_mul_left 3
    (sum_le_sum_of_subset (f := fun X => (privateSet X).card) hl)
  have ht := Nat.mul_le_mul_left t
    (sum_le_sum_of_subset (f := fun X => (mark c (privateSet X)).card) hl)
  have ha := Nat.mul_le_mul_left (3*q) (card_biUnion_le (s := D.steps) (t := D.rows))
  change 3*q*A.card ≤ _ at ha
  change (∑ X ∈ L, unpaid c q t X) ≤ _ at fees
  have eq : L.card + A.card = F.card := card_sdiff_add_card_eq_card sub
  have all := congrArg (fun i => 3*q*i) eq
  rw [Nat.mul_add] at all
  have g := grid hf hb h
  by_contra! hlarge
  have bad := Nat.mul_le_mul_left (3*q) (show B + 1 ≤ F.card from hlarge)
  omega

end
end Conjectures.Erdos272.Middle.GridCharge
