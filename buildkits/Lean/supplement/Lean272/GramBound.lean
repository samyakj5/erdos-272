module

public import Conjectures.Erdos272.DescentGramCount

/-! The rank step of Lemma lg:witness with explicit class labels.
The kernel already proves Gram.Tight.rank for the two permitted overlap
sizes. Here the diagonal can vary by row, the bonus can vary by class,
and the support can be any finite subset of the board. We work over the
naturals using the finite incidence encoding of DescentGramCount. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramBound
open Finset
open scoped BigOperators Classical
noncomputable section

variable {α : Type*} [DecidableEq α] {G : Family} {U : Block} {r n k : ℕ}

/-- Incidence inner products given by a constant background, a bonus
within each label, and an extra weight on the diagonal. -/
def Entries (G : Family) (c : Block → α) (b : ℕ) (w : α → ℕ) (d : Block → ℕ) : Prop :=
  ∀ S ∈ G, ∀ T ∈ G,
    (S ∩ T).card = b + (if c S = c T then w (c S) else 0) +
      (if S = T then d S else 0)

def classSum (c : Block → α) (f : ↥G → Fin r) (a : α) : ℕ :=
  ∑ T ∈ (univ : Finset ↥G).filter (fun T => a = c T.val), (f T).val

variable {c : Block → α} {b : ℕ} {w : α → ℕ} {d : Block → ℕ}

theorem Entries.identity (h : Entries G c b w d) (f : ↥G → Fin r) (S : ↥G) :
    ∑ x ∈ S.val, Gram.col f x =
      b * Gram.score f + w (c S.val) * classSum c f (c S.val) + d S.val * (f S).val := by
  have term (T : ↥G) :
      (∑ x ∈ S.val, if x ∈ T.val then (f T).val else 0) =
      b * (f T).val + (if c S.val = c T.val then w (c S.val) * (f T).val else 0) +
        (if S = T then d S.val * (f T).val else 0) := by
    have hf : S.val.filter (fun x => x ∈ T.val) = S.val ∩ T.val := by ext; simp
    rw [← sum_filter, hf, sum_const, smul_eq_mul, h _ S.property _ T.property]
    by_cases he : S = T
    · subst T
      simp [add_mul]
    have hn : S.val ≠ T.val := fun e => he (Subtype.ext e)
    by_cases hc : c S.val = c T.val <;> simp [he, hn, hc, add_mul]
  unfold Gram.col Gram.score classSum
  rw [sum_comm]
  simp_rw [term]
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter]
  simp [Finset.mul_sum]

/-- Equal board totals recover all row weights. For a row of larger
weight, compare the same class term at every other row of its class. -/
theorem Entries.unique (h : Entries G c b w d) (hd : ∀ S ∈ G, 0 < d S)
    (hu : ∀ S ∈ G, S ⊆ U) (f g : ↥G → Fin r)
    (he : ∀ x ∈ U, Gram.col f x = Gram.col g x)
    (hle : Gram.score g ≤ Gram.score f) : f = g := by
  have eqn (S : ↥G) :
      b * Gram.score f + w (c S.val) * classSum c f (c S.val) + d S.val * (f S).val =
      b * Gram.score g + w (c S.val) * classSum c g (c S.val) + d S.val * (g S).val := by
    rw [← h.identity, ← h.identity]
    exact sum_congr rfl (fun x hx => he x (hu _ S.property hx))
  have le (S : ↥G) : (f S).val ≤ (g S).val := by
    by_contra! hgt
    have hs := eqn S
    have hds := Nat.mul_lt_mul_of_pos_left hgt (hd _ S.property)
    have ht : classSum c g (c S.val) ≤ classSum c f (c S.val) := by
      unfold classSum
      apply sum_le_sum
      intro T hT
      have hc : c S.val = c T.val := (mem_filter.mp hT).2
      have ht' := eqn T
      rw [← hc] at ht'
      by_contra! hlt
      have hdt := Nat.mul_lt_mul_of_pos_left hlt (hd _ T.property)
      omega
    have hw := Nat.mul_le_mul_left (w (c S.val)) ht
    have hb := Nat.mul_le_mul_left b hle
    omega
  funext S
  apply Fin.ext
  apply Nat.le_antisymm (le S)
  by_contra! hlt
  exact hle.not_gt (sum_lt_sum (fun T _ => le T) ⟨S, mem_univ S, hlt⟩)

/-- The incidence bound on the actual support, even when some columns
are absent or a class is a singleton. -/
theorem Entries.card_le_support (h : Entries G c b w d) (hd : ∀ S ∈ G, 0 < d S)
    (hu : ∀ S ∈ G, S ⊆ U) : G.card ≤ U.card := by
  let R := (G.card + 1) ^ U.card + 1
  have hr : 0 < R := Nat.succ_pos _
  have lim (f : ↥G → Fin R) (x : ℤ) : Gram.col f x < (G.card + 1) * R := by
    have ht (S : ↥G) (_ : S ∈ univ) :
        (if x ∈ S.val then (f S).val else 0) ≤ R := by
      split
      · exact (f S).isLt.le
      · exact Nat.zero_le _
    have hb := sum_le_sum ht
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_coe] at hb
    unfold Gram.col
    rw [add_mul, one_mul]
    omega
  let enc (f : ↥G → Fin R) : ↥U → Fin ((G.card + 1) * R) :=
    fun x => ⟨Gram.col f x.val, lim f x.val⟩
  have hinj : Function.Injective enc := by
    intro f g he
    have heq (x : ℤ) (hx : x ∈ U) : Gram.col f x = Gram.col g x :=
      congrArg Fin.val (congrFun he ⟨x, hx⟩)
    rcases le_total (Gram.score g) (Gram.score f) with hl | hl
    · exact h.unique hd hu f g heq hl
    exact (h.unique hd hu g f (fun x hx => (heq x hx).symm) hl).symm
  have hc := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_fin, mul_pow] at hc
  by_contra! hlt
  have hp := (Nat.pow_le_pow_right hr (show U.card + 1 ≤ G.card from hlt)).trans hc
  rw [pow_succ, mul_comm (R ^ U.card)] at hp
  have hx := Nat.le_of_mul_le_mul_right hp (Nat.pow_pos hr)
  unfold R at hx
  omega

/-- Apply the class identity supplied by the witness split. -/
theorem card_le (hf : Inside n G)
    (entries : ∃ c : Block → Family, ∀ S ∈ G, ∀ T ∈ G,
      (S ∩ T).card = 1 + (if c S = c T then k - 2 else 0) +
        (if S = T then 1 else 0)) : G.card ≤ n := by
  obtain ⟨label, h⟩ := entries
  have he : Entries G label 1 (fun _ => k - 2) (fun _ => 1) := h
  have hr := he.card_le_support (U := board n) (fun _ _ => Nat.zero_lt_one)
    (fun _ hs => hf hs)
  rwa [card_board] at hr

/-- The per-witness loss bound also applies to a subfamily of the
witness level, by giving the other rows weight zero. -/
theorem weighted_le (hf : Inside n G)
    (entries : ∃ c : Block → Family, ∀ S ∈ G, ∀ T ∈ G,
      (S ∩ T).card = 1 + (if c S = c T then k - 2 else 0) +
        (if S = T then 1 else 0))
    (pay : Block → ℕ) (δ : ℕ) (hp : ∀ S ∈ G, pay S ≤ δ) :
    ∑ S ∈ G, pay S ≤ δ * n := by
  calc
    _ ≤ ∑ _ ∈ G, δ := sum_le_sum hp
    _ = G.card * δ := by rw [sum_const, smul_eq_mul]
    _ ≤ n * δ := Nat.mul_le_mul_right δ (card_le hf entries)
    _ = _ := Nat.mul_comm _ _

end
end Conjectures.Erdos272.Middle.GramBound
