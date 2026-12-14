module

public import LeanNext.StarEarly
public import LeanNext.PairBridge
public import Conjectures.Erdos272.CoprimeApply
public import Conjectures.Erdos272.CoprimeChecked

/-!
paper/tex/pairs.tex, Proposition pairs-pre and (eq:pairs-budget).
Use the checked coprime plane on the occupied aligned steps through
six. Its absolute price is 6750 at multiplier 105, so the excess
above the through allowance is at most 6420. For very short grids
it is cheaper to keep the through reservation and count all visitors.
The resulting bound uses just the board size and the avoidance minimum.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarUniform
open Finset WorstPoint ReserveGrid PairAggregate PairShape StarNumerics StarEarly
open scoped Classical BigOperators

variable {n d m k : ℕ} {F : Family} {W : Block} {c : ℤ}

def price (n m d : ℕ) :=
  let full := 105 * StarEarly.fee n m d
  if d ≤ 6 then min 6420 full else full

def cost (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => cost n m d + price n m (d+1)

/-- Charge at the lower end m and use the smallest allowance, at
the upper end k. Twice the binomial coefficient is a product. -/
def test (n m k : ℕ) : Bool :=
  let w := n-1-k
  decide (2 * (55*n + cost n m 18) < 210 * ((n-1)/4 + 2) + 5 * (w * (w-1)))

def check (n m : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => if test n m (m+j) then true else test n m m && check n (m+1) j

def boardTest (n : ℕ) :=
  check n (threshold n + 1) (1 + n/2 - threshold n)

def tests (start : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => boardTest (start+j) && tests start j

section
set_option maxRecDepth 7000
set_option maxHeartbeats 5000000

theorem test176 : tests 176 14 = true := by decide +kernel
theorem test190 : tests 190 20 = true := by decide +kernel
theorem test210 : tests 210 20 = true := by decide +kernel
theorem test230 : tests 230 20 = true := by decide +kernel
theorem test250 : tests 250 25 = true := by decide +kernel
theorem test275 : tests 275 25 = true := by decide +kernel

end

theorem tests_sound {s j : ℕ} (h : tests s j = true) (hl : s ≤ n) (hu : n < s+j) :
    boardTest n = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [tests, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (by omega : n ≤ s+j) with he|he
    · exact he.symm ▸ h.1
    exact ih h.2 he

theorem board_checked (hl : 176 ≤ n) (hu : n ≤ 299) : boardTest n = true := by
  by_cases h : n < 190
  · exact tests_sound test176 hl h
  by_cases h : n < 210
  · exact tests_sound test190 (by omega) h
  by_cases h : n < 230
  · exact tests_sound test210 (by omega) h
  by_cases h : n < 250
  · exact tests_sound test230 (by omega) h
  by_cases h : n < 275
  · exact tests_sound test250 (by omega) h
  exact tests_sound test275 (by omega) (by omega)

theorem check_sound {j : ℕ} (h : check n m j = true) (hl : m ≤ k) (hu : k < m+j) :
    ∃ i b, m ≤ i ∧ i ≤ k ∧ k ≤ b ∧ test n i b = true := by
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    rw [check] at h
    split at h
    next htest => exact ⟨m, m+j, le_rfl, hl, by omega, htest⟩
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hl with rfl|hl
    · exact ⟨_, _, le_rfl, le_rfl, le_rfl, h.1⟩
    obtain ⟨i, b, h1, h2, h3, h4⟩ := ih h.2 hl (by omega)
    exact ⟨i, b, Nat.le_of_succ_le h1, h2, h3, h4⟩

theorem cost_eq (n m d : ℕ) : cost n m d = ∑ i ∈ Icc 1 d, price n m i := by
  induction d with
  | zero => simp [cost]
  | succ d ih => rw [cost, sum_Icc_succ_top (by omega), ih]

theorem numerical (hl : 176 ≤ n) (hu : n ≤ 299) (hk : threshold n < k)
    (hh : k ≤ 1 + n/2) :
    ∃ m, 3 ≤ m ∧ m ≤ k ∧
      55*n + cost n m 18 < 105*((n-1)/4+2) + 5*(n-1-k).choose 2 := by
  have h := board_checked hl hu
  unfold boardTest at h
  obtain ⟨i, b, h1, h2, h3, h4⟩ := check_sound h (k := k) hk (by omega)
  refine ⟨i, by unfold threshold at h1; split at h1 <;> omega, h2, ?_⟩
  have ht : 2*(55*n + cost n i 18) <
      210*((n-1)/4+2) + 5*StarNegative.twice (n-1-b) := of_decide_eq_true h4
  rw [StarNegative.twice_eq] at ht
  have := Nat.choose_le_choose 2 (Nat.sub_le_sub_left h3 (n-1))
  omega

noncomputable section

private theorem rate (hl : 100 ≤ n) (hd : d ≤ 6) : pureRate n d = 66 := by
  unfold pureRate room
  rw [ite_eq_left (by omega : 2*d < n), ite_eq_left (by omega : 3*d < n),
    ite_eq_left (by omega : 4*d < n), ite_eq_left (by omega : 8*d < n),
    ite_eq_left (by omega : 12*d < n)]

/-- A mixed step admits the full coprime-plane payment in the first
six positions. The list need not contain every obstruction. -/
theorem mixed (w : Witness F n c W) (hr : Right F c) (hl : 100 ≤ n) (hu : n ≤ 299)
    (he : d ∈ StarEarly.active F c) (B : Finset ℕ) :
    Priced F n c B d 6420 := by
  obtain ⟨hd, ha, hv⟩ := mem_filter.mp he
  obtain ⟨hd1, hd6⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,h⟩ := ha.window w.good hr (card_pos.mp hv)
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have frame : ReserveGrid.Frame (cells (roots F c d) c d)
      (cells (visitors F c d) c d) α p q β l r :=
    ⟨h, hg, ha.reach w.good h⟩
  have h1 : l+r ≤ 574 := by
    have hmul := Nat.mul_le_mul_left (l+r) hd1
    omega
  have h2 : β ≤ (574:ℕ) := by
    have hβ := ha.width w.inside w.point h
    have hpos := h.pos.le.trans (h.lower.trans (h.middle.trans h.upper))
    have hmul := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ d by omega) hpos
    rw [mul_one] at hmul
    omega
  have hs := mixed_slot w.good w.inside w.point hd1 ha h l r
  have ht := (card_le_card (PairCells.assigned_sub (B := B) hs)).trans
    (trapped_le w.good hd1 h c)
  have hpay := Plane.extreme_payment frame Plane.checked Plane.elig21 h1 h2 (by decide)
  rw [(roots_slice F c d).count, ha.card_visitors, visitors_roots] at hpay
  have hp : 21 * (byStep (regular F) d).card +
      20 * (spare (cells (visitors F c d) c d) α p q β).card ≤
      20 * (joint F c d α p q β l r).card + 1350 := hpay
  refine ⟨_, hs.board, hs.label, ?_⟩
  rw [stepPrice, card_image_of_injective _ (pair_inj c hd1), rate hl hd6]
  omega

private theorem visit (w : Witness F n c W) (h3 : 3 ≤ m) (hm : m ≤ W.card)
    (hd : 0 < d) : StarNegative.countAt F c d ≤ StarEarly.fee n m d := by
  have hs : visitors F c d ⊆ longProgressions F m d := by
    intro S he
    obtain ⟨ht, hn⟩ := mem_avoids.mp he
    exact mem_filter.mpr ⟨ht, hm.trans (w.lower S
      (mem_avoids.mpr ⟨step_sub Subset.rfl d ht, hn⟩))⟩
  apply (card_le_card hs).trans
  unfold StarEarly.fee
  have := step_capacity w (show 2 ≤ m by omega) hd
  omega

theorem price_active (w : Witness F n c W) (hr : Right F c)
    (hl : 100 ≤ n) (hu : n ≤ 299) (h3 : 3 ≤ m) (hm : m ≤ W.card)
    (he : d ∈ StarEarly.active F c) (B : Finset ℕ) :
    Priced F n c B d (price n m d) := by
  obtain ⟨hd1, hd6⟩ := mem_Icc.mp (mem_filter.mp he).1
  rw [price, ite_eq_left hd6]
  rcases le_total 6420 (105 * StarEarly.fee n m d) with h|h
  · rw [min_eq_left h]
    exact mixed w hr hl hu he B
  rw [min_eq_right h]
  obtain ⟨R, hR, hlabel, hp⟩ := pure_price w B hd1
  have := visit w h3 hm hd1
  exact ⟨R, hR, hlabel, by omega⟩

theorem complete_cost (w : Witness F n c W) (hl : 100 ≤ n) (hu : n ≤ 299)
    (hk : threshold n < W.card) (h3 : 3 ≤ m) (hm : m ≤ W.card) :
    105 * (∑ i ∈ Icc 1 n, StarNegative.countAt F c i) +
        (∑ i ∈ StarEarly.active F c, price n m i) ≤
      105 * StarNegative.early F c + cost n m 18 := by
  have he : (∑ i ∈ Icc 1 18, StarNegative.countAt F c i) =
      ∑ i ∈ Icc 1 n, StarNegative.countAt F c i := by
    apply sum_subset
    · intro i hi
      rw [mem_Icc] at hi ⊢
      omega
    intro i hi hn
    by_contra h
    exact hn (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
      (StarNegative.visits_short w hk hl hu (Nat.pos_of_ne_zero h)).1⟩)
  have hshort : (Icc 1 18).filter (fun i : ℕ => i ≤ 6) = Icc 1 6 := by
    ext i
    rw [mem_filter, mem_Icc, mem_Icc]
    omega
  have hs : (∑ i ∈ StarEarly.active F c, price n m i) ≤ ∑ i ∈ Icc 1 6, price n m i :=
    sum_le_sum_of_subset (filter_subset ..)
  have ht : 105 * (∑ i ∈ (Icc 1 18).filter (fun i => ¬ i ≤ 6), StarNegative.countAt F c i) ≤
      ∑ i ∈ (Icc 1 18).filter (fun i => ¬ i ≤ 6), price n m i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [price, ite_eq_right (mem_filter.mp hi).2]
    exact Nat.mul_le_mul_left 105 (visit w h3 hm (mem_Icc.mp (mem_filter.mp hi).1).1)
  rw [← he, cost_eq,
    ← sum_filter_add_sum_filter_not (Icc 1 18) (fun i => i ≤ 6) (StarNegative.countAt F c),
    ← sum_filter_add_sum_filter_not (Icc 1 18) (fun i => i ≤ 6) (price n m),
    hshort, StarNegative.early]
  omega

/-- A fixed table at n suffices, in either orientation. -/
theorem oriented (w : Witness F n c W) (star : PairStar F n c W)
    (cap : W.card ≤ 1+n/2) (hr : Right F c) (hl : 176 ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n := by
  by_contra! big
  have hk : threshold n < W.card := by
    by_contra! h
    exact big.not_ge (small_star w star.high star.many hu h)
  have hl' : 100 ≤ n := by omega
  obtain ⟨m, h3, hm, hcost⟩ := numerical hl hu hk cap
  have hσ : (tiny F).card + (crooked (avoids F c)).card + 1 ≤ n := by
    rw [star.through_eq]
    have hs := (ReducedPairs.rooted_pairs w.good w.inside w.point big star.many).2
    omega
  obtain ⟨B, _, _, _, _, _, _, _, _, h⟩ := six_prices_list w hl' hu hk hσ big
  have hp := h (price n m) (fun _ he => price_active w hr hl' hu h3 hm he B)
  have := complete_cost w hl' hu hk h3 hm
  omega

theorem star_bound (w : Witness F n c W) (star : PairStar F n c W)
    (cap : W.card ≤ 1+n/2) (hl : 176 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w star cap hr hl hu
  have wr := PivotInside.reflect_witness w
  have many : 2 ≤ (tiny (reflect n F)).card := by
    have sub : tiny (through (reflect n F) (mirror n c)) ⊆ tiny (reflect n F) :=
      fun _ hs => mem_tiny.mpr ⟨through_sub _ _ (mem_tiny.mp hs).1,(mem_tiny.mp hs).2⟩
    refine le_trans ?_ (card_le_card sub)
    rw [PairFlags.tiny_reflect]
    exact star.many
  have high : 3 ≤ (reflected n W).card := by rw [reflected_card]; exact star.high
  have h := oriented wr (star_of_high wr many high) (by rwa [reflected_card]) hr hl hu
  rwa [reflect_card] at h

/-- The minimum-two case for this range has no table hypothesis. -/
theorem pairCase (hl : 176 ≤ n) (hu : n ≤ 299) : MiddleBridge.PairCase n := by
  intro G x u D Y w r _ hk cap
  have many : 2 ≤ (tiny G).card := by
    by_contra! low
    have := TwoPairs.three_le_second w r (by omega)
    omega
  rcases PairShape.classify w many with ⟨i,j,k,ht⟩|star
  · exact TriangleBridge.bound w.good w.inside ht (by omega) (PairBridge.triangle_test n)
  exact star_bound w star cap hl hu

theorem preliminary (hl : 176 ≤ n) (hu : n ≤ 299) : MiddlePartition.Preliminary n :=
  MiddleBridge.preliminary (by omega) (pairCase hl hu)

end

end Conjectures.Erdos272.Middle.StarUniform
