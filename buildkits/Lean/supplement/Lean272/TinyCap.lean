module

public import Conjectures.Erdos272.Basic

/-! tiny.tex 67–111.  The short-member branch on 24 positions.
The weights inequality and the outcomes of the joint searches are inputs.
We prove the transfer from the screens to the fixed-pivot exceptions. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TinyCap
open Finset
open scoped BigOperators

def short (F : Family) : Family := F.filter (fun X => X.card < 5)

/-- The weight charged to Y is 3v(Y) plus the incidences weighted by t.
The contribution of short members is computed from these charges below. -/
structure Trial where
  charge : Block → ℕ
  U : ℤ
  W : ℤ
  R : ℤ

def Trial.S (L : Trial) (F : Family) : ℤ :=
  ∑ Y ∈ short F, max 0 (42 - (L.charge Y : ℤ))

def Trial.b (L : Trial) : ℤ := 42 * 283 - L.U

def Trial.pays (L : Trial) (F : Family) : Prop :=
  42 * (F.card : ℤ) ≤ L.U + L.S F + L.W + L.R

/-- A successful screen has an upper bound on S and meets the
corresponding target for W+R. A candidate limit alone gives neither. -/
def Trial.screen (L : Trial) (F : Family) : Prop :=
  ∃ cap : ℤ, L.S F ≤ cap ∧ L.W + L.R ≤ L.b - cap - 1

/-- At a hold, the actual branch was either pruned against the original
target or covered by the explored maximum. The gap is measured against
the larger of the two. -/
def Trial.joint (L : Trial) (gap : ℤ) : Prop :=
  ∃ cap explored : ℤ,
    (L.W + L.R ≤ L.b - cap - 1 ∨ L.W + L.R ≤ explored) ∧
    gap ≤ L.b - max (L.b - cap - 1) explored

variable {F : Family} {L : Trial} {g : ℤ}

theorem necessary (many : 282 < F.card) (pay : L.pays F) :
    L.b ≤ L.S F + (L.W + L.R) := by
  unfold Trial.pays at pay
  unfold Trial.b
  omega

theorem screen_excludes (many : 282 < F.card) (pay : L.pays F)
    (ok : L.screen F) : False := by
  obtain ⟨cap, hs, hh⟩ := ok
  have := necessary many pay
  omega

/-- No bound on S from the original cap is needed to reuse the gap. -/
theorem gap_le_short (many : 282 < F.card) (pay : L.pays F)
    (joint : L.joint g) : g ≤ L.S F := by
  obtain ⟨cap, explored, branch, gap⟩ := joint
  have upper : L.W + L.R ≤ max (L.b - cap - 1) explored :=
    branch.elim (fun h => h.trans (le_max_left _ _)) (fun h => h.trans (le_max_right _ _))
  have := necessary many pay
  omega

theorem short_cap (T : Trial) (h : (short F).card ≤ 6) : T.S F ≤ 252 := by
  calc
    T.S F ≤ ∑ _Y ∈ short F, (42 : ℤ) := by
      apply sum_le_sum
      intro Y _
      exact max_le (by decide) (sub_le_self _ (Int.natCast_nonneg _))
    _ = ((short F).card : ℤ) * 42 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 252 := by omega

/-- The paper uses zero-based coordinates. Convert its four points to
the one-based blocks of the project, keeping p as the paper's label. -/
def row (a b c d : ℤ) : Block := {a + 1, b + 1, c + 1, d + 1}

def ten : Finset (Block × ℤ) :=
  {(row 0 8 9 10, 566), (row 1 7 12 23, 449), (row 1 8 9 10, 552),
   (row 9 10 17 21, 455), (row 10 11 12 22, 558), (row 10 11 12 23, 524)}

def eleven : Finset (Block × ℤ) :=
  {(row 0 11 12 13, 534), (row 1 10 11 12, 557), (row 2 11 12 13, 559),
   (row 9 10 11 22, 529), (row 11 12 13 22, 559), (row 11 12 13 23, 549)}

def holds (p : ℕ) : Finset (Block × ℤ) :=
  if p = 10 then ten else if p = 11 then eleven else ∅

private theorem six {α : Type*} [DecidableEq α] (a b c d e f : α) :
    ({a, b, c, d, e, f} : Finset α).card ≤ 6 := by
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact (card_singleton _).le

theorem list_cap (p : ℕ) : ((holds p).image Prod.fst).card ≤ 6 := by
  apply card_image_le.trans
  unfold holds
  split
  · exact six _ _ _ _ _ _
  split
  · exact six _ _ _ _ _ _
  simp

theorem list_data {p : ℕ} {X : Block} (hit : (X, g) ∈ holds p) :
    X.card = 4 ∧ ((p = 10 ∧ 449 ≤ g) ∨ (p = 11 ∧ 529 ≤ g)) := by
  unfold holds at hit
  split at hit
  · rename_i hp
    subst p
    simp only [ten, mem_insert, mem_singleton, Prod.mk.injEq] at hit
    rcases hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  split at hit
  · rename_i hp
    subst p
    simp only [eleven, mem_insert, mem_singleton, Prod.mk.injEq] at hit
    rcases hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  exact False.elim (notMem_empty _ hit)

def minimum (F : Family) (X : Block) : Prop :=
  X ∈ short F ∧ ∀ Y ∈ F, X.card ≤ Y.card

/-- After the screens every minimum lies in the same list of four-sets.
Hence all short members are minima at the same pivot. -/
theorem all_short {p : ℕ} (existsShort : (short F).Nonempty)
    (listed : ∀ X, minimum F X → ∃ gap : ℤ, (X, gap) ∈ holds p) :
    (short F).card ≤ 6 ∧ ∀ Y ∈ short F, minimum F Y := by
  obtain ⟨Z, hz⟩ := existsShort
  obtain ⟨hzF, hz4⟩ := mem_filter.mp hz
  obtain ⟨X, hx, least⟩ := exists_min_image F card ⟨Z, hzF⟩
  have hm : minimum F X := ⟨mem_filter.mpr ⟨hx, (least Z hzF).trans_lt hz4⟩, least⟩
  obtain ⟨gap, hit⟩ := listed X hm
  have four := (list_data hit).1
  have every : ∀ Y ∈ short F, minimum F Y := by
    intro Y hy
    have lt := (mem_filter.mp hy).2
    exact ⟨hy, fun T ht => (show Y.card ≤ X.card by omega).trans (least T ht)⟩
  refine ⟨(card_le_card ?_).trans (list_cap p), every⟩
  intro Y hy
  obtain ⟨k, hk⟩ := listed Y (every Y hy)
  exact mem_image.mpr ⟨(Y, k), hk, rfl⟩

/-- Either level can supply a successful screen for a fixed t. Otherwise
the t=3 level-one comparison must give a gap from the fixed-pivot table. -/
def outcome (F : Family) (p : ℕ) (data : Block → ℕ → Trial) (X : Block) : Prop :=
  (data X 4).screen F ∨ (data X 3).screen F ∨
    ∃ gap : ℤ, (X, gap) ∈ holds p ∧ (data X 3).joint gap

/-- Conditional 24-board bound in the short-member case. The no-short
search and the construction of the finite comparisons remain separate. -/
theorem bound24 (p : ℕ) (data : Block → ℕ → Trial)
    (existsShort : (short F).Nonempty)
    (weights : ∀ X, minimum F X → (data X 4).pays F ∧ (data X 3).pays F)
    (checks : ∀ X, minimum F X → outcome F p data X) : F.card ≤ 282 := by
  by_contra! many
  have residual (X : Block) (hx : minimum F X) :
      ∃ gap : ℤ, (X, gap) ∈ holds p ∧ (data X 3).joint gap := by
    rcases checks X hx with ok | ok | hit
    · exact False.elim (screen_excludes many (weights X hx).1 ok)
    · exact False.elim (screen_excludes many (weights X hx).2 ok)
    exact hit
  obtain ⟨cap, every⟩ := all_short (p := p) existsShort (by
    intro X hx
    obtain ⟨gap, hit, _⟩ := residual X hx
    exact ⟨gap, hit⟩)
  obtain ⟨X, hx⟩ := existsShort
  have hm := every X hx
  obtain ⟨gap, hit, joint⟩ := residual X hm
  have small : gap ≤ 252 :=
    (gap_le_short many (weights X hm).2 joint).trans (short_cap _ cap)
  rcases (list_data hit).2 with ⟨_, lo⟩ | ⟨_, lo⟩ <;> omega

end Conjectures.Erdos272.Middle.TinyCap
