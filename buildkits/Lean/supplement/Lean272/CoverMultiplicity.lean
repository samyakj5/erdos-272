module

public import Conjectures.Erdos272.Basic

/-!
The pointwise multiplicity test in twentyone.tex, “Branching and covers”.
We model one candidate's bits across all the classes. A class gives at most
one increment, and the first carry out of the register ends this candidate's
scan. The final theorem supplies the indexed covering hypothesis.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.CoverMultiplicity

variable {α ι : Type*}

/-- The smallest width whose carry threshold is at least m, given a
sufficient upper bound on the number of bits. -/
def width : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, m => if m ≤ 2 ^ b then width b m else b + 1

theorem width_spec (b m : ℕ) (hm : m ≤ 2 ^ b) :
    width b m ≤ b ∧ m ≤ 2 ^ width b m ∧ ∀ d < width b m, 2 ^ d < m := by
  induction b with
  | zero =>
    change 0 ≤ 0 ∧ m ≤ 2 ^ 0 ∧ ∀ d < 0, 2 ^ d < m
    exact ⟨le_rfl, hm, fun d hd => (Nat.not_lt_zero d hd).elim⟩
  | succ b ih =>
    rw [width]
    split
    · rename_i h
      obtain ⟨hw, hfit, hmin⟩ := ih h
      exact ⟨hw.trans (Nat.le_succ b), hfit, hmin⟩
    · rename_i h
      refine ⟨le_rfl, hm, ?_⟩
      intro d hd
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_of_lt_succ hd)) (lt_of_not_ge h)

/-- Increment a register starting at the low bit. A zero bit absorbs
the carry. A one bit is cleared and passes the carry to the upper bits.
At zero remaining bits the carry removes this candidate. -/
def tick : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | b + 1, x =>
    if x % 2 = 0 then some (x + 1)
    else (tick b (x / 2)).map (fun y => 2 * y)

theorem tick_spec (b x : ℕ) (hx : x < 2 ^ b) :
    tick b x = if x + 1 < 2 ^ b then some (x + 1) else none := by
  induction b generalizing x with
  | zero =>
    rw [tick, pow_zero, ite_eq_right (by omega : ¬ x + 1 < 1)]
  | succ b ih =>
    rw [pow_succ] at hx
    rw [tick, pow_succ]
    by_cases he : x % 2 = 0
    · rw [ite_eq_left he, ite_eq_left (by omega : x + 1 < 2 ^ b * 2)]
    · rw [ite_eq_right he, ih (x / 2) (by omega)]
      by_cases h : x + 1 < 2 ^ b * 2
      · rw [ite_eq_left (by omega : x / 2 + 1 < 2 ^ b), ite_eq_left h]
        exact congrArg some (show 2 * (x / 2 + 1) = x + 1 by omega)
      · rw [ite_eq_right (by omega : ¬ x / 2 + 1 < 2 ^ b), ite_eq_right h]
        rfl

/-- Scan arbitrary class indices. The hit predicate is for one fixed
candidate. There is no recursive call after overflow. -/
def scan (hit : ι → Bool) (b : ℕ) : ℕ → List ι → Option ℕ
  | x, [] => some x
  | x, i :: rest =>
    if hit i then
      match tick b x with
      | none => none
      | some y => scan hit b y rest
    else scan hit b x rest

/-- Exact register state on every input prefix, including the case where
the register already carried and the suffix was never visited. -/
theorem scan_spec (hit : ι → Bool) (b x : ℕ) (xs : List ι) (hx : x < 2 ^ b) :
    scan hit b x xs =
      if x + (xs.filter hit).length < 2 ^ b then some (x + (xs.filter hit).length)
      else none := by
  induction xs generalizing x with
  | nil =>
    change some x = if x < 2 ^ b then some x else none
    exact (ite_eq_left hx).symm
  | cons i rest ih =>
    by_cases hi : hit i = true
    · have hlen : ((i :: rest).filter hit).length = (rest.filter hit).length + 1 := by
        simp [hi]
      rw [scan, ite_eq_left hi, hlen, tick_spec b x hx]
      by_cases h : x + 1 < 2 ^ b
      · rw [ite_eq_left h]
        change scan hit b (x + 1) rest = _
        rw [ih (x + 1) h, show x + 1 + (rest.filter hit).length =
          x + ((rest.filter hit).length + 1) by omega]
      · rw [ite_eq_right h, ite_eq_right (by omega : ¬ x + ((rest.filter hit).length + 1) < 2 ^ b)]
    · have hskip : (i :: rest).filter hit = rest.filter hit := by simp [hi]
      rw [scan, ite_eq_right hi, hskip]
      exact ih x hx

/-- Six bits suffice through multiplicity 64. At multiplicity one the
minimal width is zero, so the very first hit ends the scan. -/
def charge (m : ℕ) (hit : ι → Bool) (xs : List ι) : Option ℕ :=
  scan hit (width 6 m) (2 ^ width 6 m - m) xs

theorem charge_spec {m : ℕ} (hm : 0 < m) (hmax : m ≤ 64)
    (hit : ι → Bool) (xs : List ι) :
    charge m hit xs =
      if m ≤ (xs.filter hit).length then none
      else some (2 ^ width 6 m - m + (xs.filter hit).length) := by
  have hw := (width_spec 6 m hmax).2.1
  rw [charge, scan_spec hit (width 6 m) (2 ^ width 6 m - m) xs (by omega)]
  split <;> split <;> first | rfl | omega

theorem charge_none_iff {m : ℕ} (hm : 0 < m) (hmax : m ≤ 64)
    (hit : ι → Bool) (xs : List ι) :
    charge m hit xs = none ↔ m ≤ (xs.filter hit).length := by
  rw [charge_spec hm hmax]
  split <;> simp_all

/-- For any prefix the transition to satisfied occurs on its m-th hit,
including when the next class is the last one read. -/
theorem first_carry_iff {m : ℕ} (hm : 0 < m) (hmax : m ≤ 64)
    (hit : ι → Bool) (xs : List ι) (i : ι) :
    (charge m hit xs ≠ none ∧ charge m hit (xs ++ [i]) = none) ↔
      hit i = true ∧ (xs.filter hit).length + 1 = m := by
  rw [ne_eq, charge_none_iff hm hmax, charge_none_iff hm hmax,
    List.filter_append, List.length_append]
  cases h : hit i <;> simp [h]; omega

/-- For a list of distinct class indices, count each candidate at most
once per index. Distinct classes may have identical contents. -/
theorem indexed_iff [DecidableEq α] [DecidableEq ι] {m : ℕ}
    (hm : 0 < m) (hmax : m ≤ 64) (C : ι → Finset α) (x : α)
    (xs : List ι) (hxs : xs.Nodup) :
    charge m (fun i => decide (x ∈ C i)) xs = none ↔
      m ≤ (xs.toFinset.filter fun i => x ∈ C i).card := by
  rw [charge_none_iff hm hmax]
  have hf : (xs.filter fun i => decide (x ∈ C i)).toFinset =
      xs.toFinset.filter fun i => x ∈ C i := by
    ext i
    simp
  rw [← hf, List.toFinset_card_of_nodup (hxs.filter _)]

/-- Empty residual set is equivalent to the indexed covering condition
used in the clique count. The order of distinct class indices is arbitrary. -/
theorem residual_empty_iff [DecidableEq α] [DecidableEq ι] {m : ℕ}
    (hm : 0 < m) (hmax : m ≤ 64) (C : ι → Finset α) (V : Finset α)
    (xs : List ι) (hxs : xs.Nodup) :
    (V.filter fun x => charge m (fun i => decide (x ∈ C i)) xs ≠ none) = ∅ ↔
      ∀ x ∈ V, m ≤ (xs.toFinset.filter fun i => x ∈ C i).card := by
  constructor
  · intro h x hx
    apply (indexed_iff hm hmax C x xs hxs).mp
    by_contra hn
    have hmem : x ∈ V.filter (fun y => charge m (fun i => decide (y ∈ C i)) xs ≠ none) :=
      Finset.mem_filter.mpr ⟨hx, hn⟩
    rw [h] at hmem
    exact Finset.notMem_empty x hmem
  · intro h
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hn⟩ := Finset.mem_filter.mp hx
      exact (hn ((indexed_iff hm hmax C x xs hxs).mpr (h x hx))).elim
    · intro hx
      exact (Finset.notMem_empty x hx).elim

end Conjectures.Erdos272.Middle.CoverMultiplicity
