module

public import Conjectures.Erdos272.TripleSupply

/-!
Private triples for the large-avoidance argument. Use unordered triples
as in TriplePrice. A reserved subfamily can occupy the same triple many
times, but its union pays only once. A second weight charges triples
through a designated board position, with a separate progression debit.
-/

@[expose] public section

namespace Conjectures.Erdos272.Middle.PrivateTriples

open Finset TriplePrice
open scoped Classical BigOperators
noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {n : ℕ} {c : ℤ} {F G : Family}

/-- Assign any nonnegative integral value to each unordered triple. -/
theorem weighted_pack (hf : Good F) (hb : Inside n F) (hg : G ⊆ F)
    (w : Block → ℕ) :
    (∑ T ∈ covered G, w T) + (∑ X ∈ F \ G, ∑ T ∈ privateSet X, w T) ≤
      ∑ T ∈ pool (board n), w T := by
  have pair : Set.PairwiseDisjoint (↑(F \ G) : Set Block) privateSet := by
    intro X hx Y hy hne
    apply disjoint_left.mpr
    intro T ht hu
    exact hne (TriplePrice.unique hf (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
      ht (mem_private.mp hu).1)
  have dis : Disjoint (covered G) ((F \ G).biUnion privateSet) := by
    apply disjoint_left.mpr
    intro T ht hu
    obtain ⟨Y, hy, hty⟩ := mem_biUnion.mp ht
    obtain ⟨X, hx, htx⟩ := mem_biUnion.mp hu
    obtain ⟨hF, hG⟩ := mem_sdiff.mp hx
    exact hG ((TriplePrice.unique hf hF (hg hy) htx (mem_pool.mp hty).1).symm ▸ hy)
  rw [← sum_biUnion pair, ← sum_union dis]
  apply sum_le_sum_of_subset
  intro T ht
  rcases mem_union.mp ht with ht | ht
  · obtain ⟨Y, hy, hty⟩ := mem_biUnion.mp ht
    obtain ⟨hsub, hcard, hna⟩ := mem_pool.mp hty
    exact mem_pool.mpr ⟨hsub.trans (hb (hg hy)), hcard, hna⟩
  obtain ⟨X, hx, htx⟩ := mem_biUnion.mp ht
  exact private_subset htx (hb (mem_sdiff.mp hx).1)

/-- The marked part of a triple family. Applied to privateSet X this
counts exactly the unspanned triples of X through c. -/
def marked (c : ℤ) (A : Family) : Family := A.filter fun T => c ∈ T

theorem marked_pack (hf : Good F) (hb : Inside n F) (hg : G ⊆ F) (c : ℤ) :
    (marked c (covered G)).card + (∑ X ∈ F \ G, (marked c (privateSet X)).card) ≤
      (marked c (pool (board n))).card := by
  simpa only [marked, card_eq_sum_ones, sum_filter] using
    weighted_pack hf hb hg (fun T => if c ∈ T then 1 else 0)

/-- The three positions of the marked point in a three-term progression.
The board starts at one, so the left length is c - 1. -/
def debit (n : ℕ) (c : ℤ) : ℕ :=
  (c - 1).toNat / 2 + min (c - 1).toNat ((n : ℤ) - c).toNat +
    ((n : ℤ) - c).toNat / 2

/- A code records the distance of the first term to c and the step minus one. -/
private def ray (a k : ℕ) : Finset (ℕ × ℕ) :=
  (range k).image fun i => (a * (i + 1), i)

private theorem mem_ray {a k : ℕ} {p : ℕ × ℕ} :
    p ∈ ray a k ↔ p.2 < k ∧ p.1 = a * (p.2 + 1) := by
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact ⟨mem_range.mp hi, rfl⟩
  rintro ⟨hi, he⟩
  exact mem_image.mpr ⟨p.2, mem_range.mpr hi, Prod.ext he.symm rfl⟩

private theorem ray_card (a k : ℕ) : (ray a k).card = k := by
  rw [ray, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_range]

private def codes (l r : ℕ) : Finset (ℕ × ℕ) :=
  ray 2 (l / 2) ∪ ray 1 (min l r) ∪ ray 0 (r / 2)

private theorem codes_card (l r : ℕ) :
    (codes l r).card = l / 2 + min l r + r / 2 := by
  have h₁ : Disjoint (ray 2 (l / 2)) (ray 1 (min l r)) := by
    apply disjoint_left.mpr
    intro p hp hq
    have := (mem_ray.mp hp).2
    have := (mem_ray.mp hq).2
    omega
  have h₂ : Disjoint (ray 2 (l / 2) ∪ ray 1 (min l r)) (ray 0 (r / 2)) := by
    apply disjoint_left.mpr
    intro p hp hq
    simp only [mem_union, mem_ray] at hp hq
    omega
  rw [codes, card_union_of_disjoint h₂, card_union_of_disjoint h₁,
    ray_card, ray_card, ray_card]

private def fromCode (c : ℤ) (p : ℕ × ℕ) : Block :=
  seqAP (c - p.1) (p.2 + 1) 3

private theorem start_three (x : ℤ) (i : ℕ) : lo (seqAP x (i + 1) 3) = x := by
  have h := seqAP_line x (Nat.succ_pos i) (by decide : 0 < 3)
  apply le_antisymm (lo_le (mem_seqAP.mpr ⟨0, by decide, by simp⟩))
  obtain ⟨j, _, hj⟩ := mem_seqAP.mp (lo_mem h.ne)
  have hpos : 0 ≤ (j : ℤ) * (↑(i + 1 : ℕ) : ℤ) :=
    Int.mul_nonneg (by omega) (by omega)
  change x + (j : ℤ) * (↑(i + 1 : ℕ) : ℤ) = lo (seqAP x (i + 1) 3) at hj
  rw [← hj]
  exact le_add_of_nonneg_right hpos

private theorem code_inj (c : ℤ) : Function.Injective (fromCode c) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ he
  change seqAP (c - a) (i + 1) 3 = seqAP (c - b) (j + 1) 3 at he
  have hlo := congrArg lo he
  rw [start_three, start_three] at hlo
  have ha := (seqAP_line (c - a) (Nat.succ_pos i) (by decide : 0 < 3)).width
  have hb := (seqAP_line (c - b) (Nat.succ_pos j) (by decide : 0 < 3)).width
  rw [seqAP_card _ (Nat.succ_pos i), he] at ha
  rw [seqAP_card _ (Nat.succ_pos j)] at hb
  have hab : a = b := by omega
  have hij : i = j := by
    norm_num at ha hb
    omega
  exact Prod.ext hab hij

private theorem code_valid (hc : c ∈ board n) {p : ℕ × ℕ}
    (hp : p ∈ codes (c - 1).toNat ((n : ℤ) - c).toNat) :
    fromCode c p ⊆ board n ∧ (fromCode c p).card = 3 ∧
    c ∈ fromCode c p ∧ AP (fromCode c p) := by
  have h := mem_board.mp hc
  have hv : p.1 ≤ (c - 1).toNat ∧
      2 * (p.2 + 1) ≤ ((n : ℤ) - c).toNat + p.1 ∧
      (p.1 = 0 ∨ p.1 = p.2 + 1 ∨ p.1 = 2 * (p.2 + 1)) := by
    simp only [codes, mem_union, mem_ray] at hp
    have := min_le_left (c - 1).toNat ((n : ℤ) - c).toNat
    have := min_le_right (c - 1).toNat ((n : ℤ) - c).toNat
    omega
  unfold fromCode
  refine ⟨?_, seqAP_card _ (Nat.succ_pos _), ?_,
    (seqAP_line _ (Nat.succ_pos _) (by decide : 0 < 3)).ap⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_seqAP.mp hx
    apply mem_board.mpr
    interval_cases i <;> norm_num <;> omega
  apply mem_seqAP.mpr
  rcases hv.2.2 with hz | ho | ht
  · exact ⟨0, by decide, by simp [hz]⟩
  · exact ⟨1, by decide, by norm_num; omega⟩
  exact ⟨2, by decide, by norm_num; omega⟩

private theorem erase_bound {A : Family}
    (hc : c ∈ board n) (ha : ∀ T ∈ A, T ⊆ board n ∧ T.card = 3 ∧ c ∈ T) :
    A.card ≤ (n - 1).choose 2 := by
  have h : A.card ≤ (powersetCard 2 ((board n).erase c)).card := by
    apply card_le_card_of_injOn (fun T : Block => T.erase c)
    · intro T ht
      obtain ⟨hs, hk, hm⟩ := ha T ht
      exact mem_powersetCard.mpr ⟨erase_subset_erase c hs, by
        rw [card_erase_of_mem hm, hk]⟩
    intro T ht U hu he
    change T.erase c = U.erase c at he
    calc
      T = insert c (T.erase c) := (insert_erase (ha T ht).2.2).symm
      _ = insert c (U.erase c) := by rw [he]
      _ = U := insert_erase (ha U hu).2.2
  rw [card_powersetCard, card_erase_of_mem hc, card_board] at h
  exact h

/-- The marked nonprogression supply D_n(c), without a reflection hypothesis. -/
theorem marked_supply (hc : c ∈ board n) :
    (marked c (pool (board n))).card + debit n c ≤ (n - 1).choose 2 := by
  let A := codes (c - 1).toNat ((n : ℤ) - c).toNat
  have he : (A.image (fromCode c)).card = debit n c := by
    rw [card_image_of_injective _ (code_inj c)]
    exact codes_card _ _
  have hd : Disjoint (marked c (pool (board n))) (A.image (fromCode c)) := by
    apply disjoint_left.mpr
    intro T ht hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    exact (mem_pool.mp (mem_filter.mp ht).1).2.2 (code_valid hc hp).2.2.2
  rw [← he, ← card_union_of_disjoint hd]
  apply erase_bound hc
  intro T ht
  rcases mem_union.mp ht with ht | ht
  · obtain ⟨ht, hm⟩ := mem_filter.mp ht
    exact ⟨(mem_pool.mp ht).1, (mem_pool.mp ht).2.1, hm⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
  obtain ⟨hs, hk, hm, _⟩ := code_valid hc hp
  exact ⟨hs, hk, hm⟩

def weight (c : ℤ) (a b : ℕ) (A : Family) : ℕ :=
  a * A.card + b * (marked c A).card

def supply (n : ℕ) (c : ℤ) (a b : ℕ) : ℕ :=
  a * (n.choose 3 - (n - 1)^2 / 4) + b * ((n - 1).choose 2 - debit n c)

private theorem scale_sum (A : Family) (a : ℕ) (f : Block → ℕ) :
    (∑ X ∈ A, a * f X) = a * ∑ X ∈ A, f X := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert X A hx ih =>
    rw [sum_insert hx, sum_insert hx, ih, Nat.mul_add]

/-- Charge a units per private triple plus b more through the marked point.
The covered triples of G are debited under exactly the same weights. -/
theorem joint_budget (hf : Good F) (hb : Inside n F) (hg : G ⊆ F)
    (hc : c ∈ board n) (a b : ℕ) :
    weight c a b (covered G) + (∑ X ∈ F \ G, weight c a b (privateSet X)) ≤
      supply n c a b := by
  have h₁ : (covered G).card + (∑ X ∈ F \ G, (privateSet X).card) ≤
      n.choose 3 - (n - 1)^2 / 4 := by
    have := pack hf hb hg
    have := card_pool_le n
    omega
  have h₂ : (marked c (covered G)).card +
      (∑ X ∈ F \ G, (marked c (privateSet X)).card) ≤
      (n - 1).choose 2 - debit n c := by
    have := marked_pack hf hb hg c
    have := marked_supply hc
    omega
  have hw := Nat.add_le_add (Nat.mul_le_mul_left a h₁) (Nat.mul_le_mul_left b h₂)
  rw [Nat.mul_add, Nat.mul_add] at hw
  unfold weight supply
  rw [sum_add_distrib, scale_sum, scale_sum]
  omega

/-- A finite threshold comparison sufficient for a bound on the whole family. -/
theorem joint_bound (hf : Good F) (hb : Inside n F) (hg : G ⊆ F)
    (hc : c ∈ board n) {a b q B : ℕ}
    (cert : supply n c a b + q * G.card +
        (∑ X ∈ F \ G, (q - weight c a b (privateSet X))) <
      q * (B + 1) + weight c a b (covered G)) : F.card ≤ B := by
  have hw := joint_budget hf hb hg hc a b
  have h : q * (F \ G).card ≤
      (∑ X ∈ F \ G, weight c a b (privateSet X)) +
      ∑ X ∈ F \ G, (q - weight c a b (privateSet X)) := by
    rw [← sum_add_distrib, Nat.mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro X _
    omega
  have he := congrArg (q * ·) (card_sdiff_add_card_eq_card hg)
  rw [Nat.mul_add] at he
  by_contra! hbig
  have := Nat.mul_le_mul_left q (show B + 1 ≤ F.card by omega)
  omega

end
end Conjectures.Erdos272.Middle.PrivateTriples
