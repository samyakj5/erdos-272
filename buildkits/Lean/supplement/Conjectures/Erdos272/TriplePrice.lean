module
public import Conjectures.Erdos272.Basic

/-! The price inequality for the interval-grid calculations. Triples here
are unordered. We debit each triple in the covered union only once. -/
@[expose] public section
namespace Conjectures.Erdos272.TriplePrice
open Finset
open scoped Classical
noncomputable section

variable {F G : Family} {T X Y V : Block} {n q : ℕ}

/-- All nonprogression triples available on a board. -/
def pool (V : Block) : Family :=
  (powersetCard 3 V).filter fun T => ¬ AP T

/-- A triple is available to the row if it is contained in no progression
inside that row. -/
def privateSet (X : Block) : Family :=
  (powersetCard 3 X).filter fun T => ¬ ∃ P ⊆ X, AP P ∧ T ⊆ P

def covered (G : Family) : Family := G.biUnion pool

def excess (q : ℕ) (X : Block) : ℕ := q - (privateSet X).card

@[simp] theorem mem_pool : T ∈ pool V ↔ T ⊆ V ∧ T.card = 3 ∧ ¬ AP T := by
  simp only [pool, mem_filter, mem_powersetCard, and_assoc]

@[simp] theorem mem_private :
    T ∈ privateSet X ↔ T ⊆ X ∧ T.card = 3 ∧ ¬ ∃ P ⊆ X, AP P ∧ T ⊆ P := by
  simp only [privateSet, mem_filter, mem_powersetCard, and_assoc]

theorem unique (hf : Good F) (hx : X ∈ F) (hy : Y ∈ F)
    (ht : T ∈ privateSet X) (hty : T ⊆ Y) : X = Y := by
  obtain ⟨htx, _, h⟩ := mem_private.mp ht
  by_contra hne
  exact h ⟨X ∩ Y, inter_subset_left, hf hx hy hne, subset_inter htx hty⟩

theorem private_subset (ht : T ∈ privateSet X) (hx : X ⊆ V) : T ∈ pool V := by
  obtain ⟨htx, h3, hn⟩ := mem_private.mp ht
  exact mem_pool.mpr ⟨htx.trans hx, h3, fun h => hn ⟨T,htx,h,Subset.rfl⟩⟩

theorem pack (hf : Good F) (hb : Inside n F) (hg : G ⊆ F) :
    (covered G).card + ∑ X ∈ F \ G, (privateSet X).card ≤ (pool (board n)).card := by
  have pair : Set.PairwiseDisjoint (↑(F \ G) : Set Block) privateSet := by
    intro X hx Y hy hne
    apply disjoint_left.mpr
    intro T ht hu
    exact hne (unique hf (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 ht (mem_private.mp hu).1)
  have dis : Disjoint (covered G) ((F \ G).biUnion privateSet) := by
    apply disjoint_left.mpr
    intro T ht hu
    obtain ⟨Y,hy,hty⟩ := mem_biUnion.mp ht
    obtain ⟨X,hx,htx⟩ := mem_biUnion.mp hu
    obtain ⟨hxF,hxG⟩ := mem_sdiff.mp hx
    exact hxG ((unique hf hxF (hg hy) htx (mem_pool.mp hty).1).symm ▸ hy)
  rw [← card_biUnion pair, ← card_union_of_disjoint dis]
  apply card_le_card
  intro T ht
  rcases mem_union.mp ht with h | h
  · obtain ⟨Y,hy,hY⟩ := mem_biUnion.mp h
    obtain ⟨hty,h3,hn⟩ := mem_pool.mp hY
    exact mem_pool.mpr ⟨hty.trans (hb (hg hy)),h3,hn⟩
  · obtain ⟨Y,hy,hY⟩ := mem_biUnion.mp h
    exact private_subset hY (hb (mem_sdiff.mp hy).1)

/-- The family G can be any chosen subset, in particular the progression
members of length at least six. -/
theorem price (hf : Good F) (hb : Inside n F) (hg : G ⊆ F) (q : ℕ) :
    q * F.card + (covered G).card ≤
      (pool (board n)).card + q * G.card + ∑ X ∈ F \ G, excess q X := by
  have h : q * (F \ G).card ≤
      (∑ X ∈ F \ G, (privateSet X).card) + ∑ X ∈ F \ G, excess q X := by
    rw [← sum_add_distrib, Nat.mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro X _
    unfold excess
    omega
  have t := pack hf hb hg
  have e := congrArg (q * ·) (card_sdiff_add_card_eq_card hg)
  rw [Nat.mul_add] at e
  omega

theorem bound (hf : Good F) (hb : Inside n F) (hg : G ⊆ F) {B : ℕ}
    (cert : (pool (board n)).card + q * G.card + ∑ X ∈ F \ G, excess q X <
      q * (B + 1) + (covered G).card) : F.card ≤ B := by
  have h := price hf hb hg q
  by_contra! hn
  have := Nat.mul_le_mul_left q (show B + 1 ≤ F.card by omega)
  omega

end
end Conjectures.Erdos272.TriplePrice
