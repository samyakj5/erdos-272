module

public import Conjectures.Erdos272.DescentSupply

/-! A short sieve for boards with at most 999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ReserveGrid.Refined
variable {d n b : ℕ}

def GoodDivisor (d : ℕ) : Prop :=
  2 ≤ d ∧
  (d ≤ 2 ∨ d % 2 ≠ 0) ∧
  (d ≤ 3 ∨ d % 3 ≠ 0) ∧
  (d ≤ 5 ∨ d % 5 ≠ 0) ∧
  (d ≤ 7 ∨ d % 7 ≠ 0) ∧
  (d ≤ 11 ∨ d % 11 ≠ 0) ∧
  (d ≤ 13 ∨ d % 13 ≠ 0) ∧
  (d ≤ 17 ∨ d % 17 ≠ 0) ∧
  (d ≤ 19 ∨ d % 19 ≠ 0) ∧
  (d ≤ 23 ∨ d % 23 ≠ 0) ∧
  (d ≤ 29 ∨ d % 29 ≠ 0) ∧
  (d ≤ 31 ∨ d % 31 ≠ 0)

instance (d : ℕ) : Decidable (GoodDivisor d) := by unfold GoodDivisor; infer_instance

def fine (n : ℕ) := (Icc 1 n).filter GoodDivisor

@[simp] theorem mem_fine : d ∈ fine n ↔ d ≤ n ∧ GoodDivisor d := by
  simp only [fine,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨le_trans (by decide) h.2.1,h.1⟩,h.2⟩⟩

theorem lb (h : d ∈ fine n) : 2 ≤ d := (mem_fine.mp h).2.1

theorem fine_prime (hd : d.Prime) (hl : d ≤ n) : d ∈ fine n := by
  have ok (x : ℕ) (hx : 2 ≤ x) : d ≤ x ∨ d%x ≠ 0 := by
    by_cases he : d ≤ x
    · exact .inl he
    have hu := (Nat.prime_def_lt'.mp hd).2 x hx (by omega)
    rw [Nat.dvd_iff_mod_eq_zero] at hu
    exact .inr hu
  exact mem_fine.mpr ⟨hl,hd.two_le,ok 2 (by decide),
    ok 3 (by decide),
    ok 5 (by decide),
    ok 7 (by decide),
    ok 11 (by decide),
    ok 13 (by decide),
    ok 17 (by decide),
    ok 19 (by decide),
    ok 23 (by decide),
    ok 29 (by decide),
    ok 31 (by decide)⟩

def accumulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if GoodDivisor (n+1) then f (n+1) else 0) + accumulate f n

theorem accumulate_sound (n : ℕ) (f : ℕ → ℕ) :
    accumulate f n = ∑ d ∈ fine n, f d := by
  induction n with
  | zero => simp [accumulate,fine]
  | succ n ih =>
    rw [accumulate,ih]
    by_cases h : GoodDivisor (n+1)
    · have he : fine (n+1) = insert (n+1) (fine n) := by
        ext d
        rw [mem_insert,mem_fine,mem_fine]
        constructor
        · rintro ⟨h1,h2⟩
          exact (eq_or_lt_of_le h1).imp id (fun hh => ⟨by omega,h2⟩)
        rintro (rfl|⟨h1,h2⟩)
        · exact ⟨le_rfl,h⟩
        exact ⟨by omega,h2⟩
      rw [he,sum_insert (by simp),ite_eq_left h]
    have he : fine (n+1) = fine n := by
      ext d
      rw [mem_fine,mem_fine]
      constructor
      · rintro ⟨hh,hg⟩
        have : d ≠ n+1 := fun e => h (e ▸ hg)
        exact ⟨by omega,hg⟩
      exact fun ⟨hh,hg⟩ => ⟨by omega,hg⟩
    rw [he,ite_eq_right h,zero_add]

def H (n : ℕ) := ∑ d ∈ fine n, (1:ℚ)/d

theorem approx {a : ℕ → ℕ} {f : ℕ → ℚ} {u : ℕ}
    (hf : ∀ d ∈ fine n, 1000000*f d ≤ (a d:ℚ))
    (h : accumulate a n ≤ u) : 1000000*∑ d ∈ fine n, f d ≤ (u:ℚ) := by
  rw [mul_sum]
  refine (sum_le_sum hf).trans ?_
  rw [accumulate_sound] at h
  exact_mod_cast h

def harmonic (d : ℕ) := 1000000/d+1
def square (d : ℕ) := 1000000/d^2+1

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
theorem fine_square : accumulate square 999 ≤ 453000 := by decide +kernel

theorem fine_sub (h : n ≤ b) : fine n ⊆ fine b :=
  fun _ hd => mem_fine.mpr ⟨(mem_fine.mp hd).1.trans h,(mem_fine.mp hd).2⟩

theorem wt_bound (hn : n ≤ 999) : ∑ d ∈ fine n, wt d ≤ 453/1000 := by
  refine (wt_mono (fine_sub hn)).trans ?_
  have h : ∀ d ∈ fine 999, 1000000*wt d ≤ (square d:ℚ) := by
    intro d hd
    have hh := lb hd
    have hx := (div_floor 1000000 (show 0 < d^2 by exact pow_pos (by omega) _)).2
    unfold square wt
    rw [← mul_div_assoc,mul_one]
    exact_mod_cast hx
  have h1 := approx h fine_square
  norm_num at h1
  linarith only [h1]

abbrev Check (b h c : ℕ) : Prop :=
  accumulate harmonic b ≤ h*10000 ∧ accumulate (fun _ => 1) b ≤ c

theorem Check.sound {v c : ℕ} (h : Check b v c) (hn : n ≤ b) :
    H n ≤ (v:ℚ)/100 ∧ (fine n).card ≤ c := by
  have hh : ∀ d ∈ fine b, 1000000*((1:ℚ)/d) ≤ (harmonic d:ℚ) := by
    intro d hd
    have hl := lb hd
    have hx := (div_floor 1000000 (show 0 < d by omega)).2
    unfold harmonic
    rw [← mul_div_assoc,mul_one]
    exact_mod_cast hx
  have hv : 1000000*H b ≤ (↑(v*10000:ℕ):ℚ) :=
    approx (f := fun d => (1:ℚ)/d) hh h.1
  have hu : H n ≤ H b := sum_le_sum_of_subset_of_nonneg (fine_sub hn)
    (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
  push_cast at hv
  have hc := h.2
  rw [accumulate_sound] at hc
  refine ⟨by linarith only [hv,hu], (card_le_card (fine_sub hn)).trans ?_⟩
  simpa using hc

end ReserveGrid.Refined
end
end Conjectures.Erdos272
