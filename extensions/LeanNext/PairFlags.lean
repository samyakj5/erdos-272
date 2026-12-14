module

public import LeanNext.PairBlockers
public import Conjectures.Erdos272.ReserveGridOrientation

/-!
Both flags of the tests in pairs.tex 654–675. For the negative flag
only rooted intervals can occur at an unblocked step. The rectangle
for them excludes the singleton and both possible two-term intervals,
as in pairs.tex 457–464. The final reduction covers both orientations
and handles the absence of regular avoiders directly.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PairFlags
open Finset ReserveGrid PairWindow PairAggregate PairBlockers
open scoped Classical BigOperators
noncomputable section

variable {n d m u l r σ : ℕ} {c : ℤ} {F : Family} {B : Finset ℕ}
  {W : Block} {V : Pool}

def longBox (l r : ℕ) : Pool :=
  (((box l r).erase (0,0)).erase (-1,0)).erase (0,1)

private theorem erase_count (V : Pool) (e : Pair) :
    (V.erase e).card = V.card - (if e ∈ V then 1 else 0) := by
  by_cases he : e ∈ V
  · rw [card_erase_of_mem he, ite_eq_left he]
  rw [erase_eq_of_notMem he, ite_eq_right he, Nat.sub_zero]

/-- The exact rectangle of the through-only test, including empty axes. -/
theorem long_count (l r : ℕ) :
    (longBox l r).card = (l + 1) * (r + 1) - 1 -
      (if 0 < l then 1 else 0) - (if 0 < r then 1 else 0) := by
  have h0 : (0,0) ∈ box l r := by
    apply mem_box.mpr
    dsimp
    omega
  have hl : (-1,0) ∈ (box l r).erase (0,0) ↔ 0 < l := by
    rw [mem_erase, mem_box]
    constructor
    · intro h
      dsimp at h
      omega
    exact fun h => ⟨by decide, by dsimp; omega⟩
  have hr : (0,1) ∈ ((box l r).erase (0,0)).erase (-1,0) ↔ 0 < r := by
    rw [mem_erase, mem_erase, mem_box]
    constructor
    · intro h
      dsimp at h
      omega
    exact fun h => ⟨by decide, by decide, by dsimp; omega⟩
  rw [longBox, erase_count, erase_count, card_erase_of_mem h0, card_box,
    show (l + 1) * (r + 1) = l * r + (l + r) + 1 by ring]
  simp only [hl, hr]

theorem long_cell {e : Pair} (he : e ∈ box l r) (h : e.1 + 2 ≤ e.2) :
    e ∈ longBox l r := by
  refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, he⟩⟩⟩
  all_goals
    rintro rfl
    simp at h

/-- The unprotected primitive pairs are mixed and so use long cells.
Their missing cells are accounted for at weight 100. -/
theorem long_bound (hv : Grid V l r ∨ (V = ∅ ∧ l = 0 ∧ r = 0)) (hu : 100 ≤ u) :
    u * V.card + 100 * (prim l r).card ≤
      u * (longBox l r).card + 100 * (bills V l r).card := by
  rcases hv with h | ⟨rfl, rfl, rfl⟩
  · have hv : V ⊆ longBox l r := fun e he => long_cell (h.cells he) (h.long e he)
    have hs : prim l r \ bills V l r ⊆ longBox l r \ V := by
      intro e he
      obtain ⟨hb, hn, hx, hy⟩ := h.absent he
      exact mem_sdiff.mpr ⟨long_cell hb (by omega), hn⟩
    have h1 := card_le_card hs
    have h2 := card_sdiff_add_card_eq_card hv
    have h3 := card_sdiff_add_card_eq_card
      (show bills V l r ⊆ prim l r from filter_subset ..)
    have h4 : V.card + (prim l r).card ≤
        (longBox l r).card + (bills V l r).card := by omega
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
    have h5 := Nat.mul_le_mul_left v (card_le_card hv)
    linarith only [h4, h5]
  simp [prim_zero]

def BareBound (n d u : ℕ) (c a : ℤ) : Prop :=
  ∀ l ≤ leftLimit c d, ∀ r ≤ rightLimit n c d,
    (u : ℤ) * (longBox l r).card - 100 * ((prim l r).card : ℤ) ≤ a

theorem choose_bare {a : ℤ} (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hd : 0 < d) (hv : ¬ (visitors F c d).Nonempty) (hu : 100 ≤ u)
    (ht : BareBound n d u c a) (B : Finset ℕ) :
    ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      stepPrice F c B u d R ≤ a := by
  obtain ⟨l, r, hgrid, _⟩ := root_bounds hb hc d
  have hs := pure_slot hf hb c hd l r
  refine ⟨_, hs.board, hs.label, ?_⟩
  have he := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hv)
  have hempty := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [stepPrice, ← visitors_roots F c d, he, Nat.add_zero, hempty, card_empty,
    Nat.cast_zero, zero_sub, mul_neg, ← sub_eq_add_neg, card_image_of_injective _ (pair_inj c hd)]
  obtain ⟨hl, hr⟩ := root_limits hb hd hgrid
  have hprice := long_bound hgrid hu
  rw [(roots_slice F c d).count] at hprice
  zify at hprice
  exact le_trans (by linarith only [hprice]) (ht l hl r hr)

def NegativeChecks (n m s σ : ℕ) (c : ℤ) : Prop :=
  m ≤ 1 + n / 2 →
  ∀ B, Candidate (limit n m) B → B.Nonempty → (2 ≤ s → (∏ i ∈ B, i) ≤ n - 1) →
    ∃ u : ℕ, 100 ≤ u ∧ ∃ cap : ℕ → ℤ,
      (∀ d ∈ live n B, BareBound n d u c (cap d)) ∧
      overhead n m u c B + (∑ d ∈ live n B, cap d) < target n m u σ

theorem negative_budget {cap : ℕ → ℤ} (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : ¬ ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty)
    (ha : ∀ d ∈ live n B, Aligned F c d) (hu : 100 ≤ u)
    (ht : ∀ d ∈ live n B, BareBound n d u c (cap d)) :
    ∃ K, Legal n c B K ∧ budget F n c B u K ≤ fixedCost F n c B u + ∑ d ∈ live n B, cap d := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧ stepPrice F c B u d R ≤ cap d := by
    by_cases hd : d ∈ live n B
    · have hv : ¬ (visitors F c d).Nonempty := fun h => hn ⟨d, ha d hd, h⟩
      obtain ⟨R, hR⟩ := choose_bare hf hb hc (mem_Icc.mp (mem_filter.mp hd).1).1 hv hu (ht d hd) B
      exact ⟨R, fun _ => hR⟩
    exact ⟨∅, fun h => (hd h).elim⟩
  choose K h using one
  refine ⟨K, ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2.1⟩, ?_⟩
  unfold budget
  exact add_le_add le_rfl (sum_le_sum fun d hd => (h d hd).2.2)

theorem negative_suffices (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hw : W ∈ avoids F c) (h3 : 3 ≤ W.card)
    (hm : ∀ I ∈ avoids F c, W.card ≤ I.card)
    (hσ : (tiny (through F c)).card + (crooked (avoids F c)).card + σ ≤ n)
    (hne : (avoids (regular F) c).Nonempty)
    (hn : ¬ ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty)
    (checks : NegativeChecks n W.card (tiny (through F c)).card σ c) :
    F.card ≤ szabo n := by
  have ho := witnessed F c (limit n W.card)
  have ht := candidate F c (limit n W.card)
  have ha := live_aligned hf hb hm (by omega)
  have hne' := negative_flag hf hb hm (by omega) hne hn
  have hsmall : W.card ≤ 1 + n / 2 := le_of_not_gt fun h => hn (positive_flag hb hm hne h)
  obtain ⟨u, hu, cap, hcap, hcost⟩ :=
    checks hsmall _ ht hne' (product_limit hf hb ho ht)
  obtain ⟨K, hk, hbudget⟩ := negative_budget hf hb hc hn ha hu hcap
  have hsub : tiny F ⊆ tiny (through F c) := by
    intro S hs
    obtain ⟨hs, hsize⟩ := mem_tiny.mp hs
    refine mem_tiny.mpr ⟨mem_through.mpr ⟨hs, ?_⟩, hsize⟩
    by_contra h
    have := hm S (mem_avoids.mpr ⟨hs, h⟩)
    omega
  have := card_le_card hsub
  apply budget_suffices hf hb hc ho hk hw (σ := σ) (by omega) hu
  have h := blocked_bound hf hb hc hm (by omega) ho
  refine lt_of_le_of_lt (hbudget.trans ?_) hcost
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.natCast_nonneg u))) le_rfl

/-- If every avoider is crooked the rooted estimate alone suffices.
Keep the actual number of tiny rows instead of replacing it by the
size of the common part of the avoiders. -/
theorem no_regular (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (h3 : 3 ≤ W.card)
    (hm : ∀ I ∈ avoids F c, W.card ≤ I.card)
    (hσ : (tiny (through F c)).card + (crooked (avoids F c)).card + σ ≤ n)
    (hn : ¬ (avoids (regular F) c).Nonempty) : F.card ≤ szabo n := by
  have hav : avoids F c ⊆ crooked (avoids F c) := by
    intro S hs
    refine mem_crooked.mpr ⟨hs, fun hap => ?_⟩
    obtain ⟨hsf, hcs⟩ := mem_avoids.mp hs
    exact hn ⟨S, mem_avoids.mpr ⟨mem_regular.mpr ⟨hsf, hap, h3.trans (hm S hs)⟩, hcs⟩⟩
  have hsub := through_sub F c
  have hstar := star_through F c
  have h1 := crooked_count (hf.sub hsub) (hb.sub hsub) hstar (redirect_empty hstar)
  have h2 := regular_pay (hb.sub hsub) hstar hsub (safe_empty n (through F c) c)
  simp only [sdiff_empty] at h1 h2
  have h3' := card_sdiff_add_card_eq_card
    (covered_sub c ((hb.sub hsub).sub (regular_sub _)))
  have h4 := split_regular (through F c)
  have h5 := split_through F c
  have h6 := card_le_card hav
  have h7 := base_decomp hc
  have h8 := credit_cap hb c
  unfold szabo
  omega

/-- The two tests on the oriented board. -/
def BothChecks (n m s σ : ℕ) (c : ℤ) : Prop :=
  Checks n m s σ c ∧ NegativeChecks n m s σ c

theorem oriented (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hw : W ∈ avoids F c) (h3 : 3 ≤ W.card)
    (hm : ∀ I ∈ avoids F c, W.card ≤ I.card)
    (hσ : (tiny (through F c)).card + (crooked (avoids F c)).card + σ ≤ n)
    (hr : Right F c) (checks : BothChecks n W.card (tiny (through F c)).card σ c) :
    F.card ≤ szabo n := by
  by_cases hne : (avoids (regular F) c).Nonempty
  · by_cases ha : ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty
    · exact checks_suffice hf hb hc hw h3 hm hσ hr ha checks.1
    exact negative_suffices hf hb hc hw h3 hm hσ hne ha checks.2
  exact no_regular hf hb hc h3 hm hσ hne

theorem tiny_reflect (F : Family) (n : ℕ) (c : ℤ) :
    (tiny (through (reflect n F) (mirror n c))).card = (tiny (through F c)).card := by
  have h : tiny (through (reflect n F) (mirror n c)) = reflect n (tiny (through F c)) := by
    ext S
    simp
  rw [h, reflect_card]

theorem crooked_reflect (F : Family) (n : ℕ) (c : ℤ) :
    (crooked (avoids (reflect n F) (mirror n c))).card = (crooked (avoids F c)).card := by
  have h : crooked (avoids (reflect n F) (mirror n c)) = reflect n (crooked (avoids F c)) := by
    ext S
    simp [ap_reverse]
  rw [h, reflect_card]

/-- The full pair-budget reduction at a centre with avoidance minimum
at least three. The only extra estimates are the discarded-row bound
and purely numerical tests for the two possible orientations. -/
theorem flags_suffice (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hw : W ∈ avoids F c) (h3 : 3 ≤ W.card)
    (hm : ∀ I ∈ avoids F c, W.card ≤ I.card)
    (hσ : (tiny (through F c)).card + (crooked (avoids F c)).card + σ ≤ n)
    (left : BothChecks n W.card (tiny (through F c)).card σ c)
    (right : BothChecks n W.card (tiny (through F c)).card σ (mirror n c)) :
    F.card ≤ szabo n := by
  rcases orientation hf n c with hr | hr
  · exact oriented hf hb hc hw h3 hm hσ hr left
  have hw' : reflected n W ∈ avoids (reflect n F) (mirror n c) := by
    rw [avoids_reverse, mem_reflect, reflected_reflected]
    exact hw
  have hm' : ∀ I ∈ avoids (reflect n F) (mirror n c), (reflected n W).card ≤ I.card := by
    intro I hi
    rw [avoids_reverse, mem_reflect] at hi
    simpa using hm _ hi
  have hσ' : (tiny (through (reflect n F) (mirror n c))).card +
      (crooked (avoids (reflect n F) (mirror n c))).card + σ ≤ n := by
    rw [tiny_reflect, crooked_reflect]
    exact hσ
  have hcheck : BothChecks n (reflected n W).card
      (tiny (through (reflect n F) (mirror n c))).card σ (mirror n c) := by
    rw [reflected_card, tiny_reflect]
    exact right
  have h := oriented (hf.reverse n) hb.reverse (mirror_board.mpr hc) hw'
    (by rwa [reflected_card]) hm' hσ' hr hcheck
  rwa [reflect_card] at h

end
end Conjectures.Erdos272.Middle.PairFlags
