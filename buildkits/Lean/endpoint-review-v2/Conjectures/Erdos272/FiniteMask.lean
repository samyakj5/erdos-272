module

public import Conjectures.Erdos272.Basic

/-! Bit masks for the intersection graph of a finite interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace FiniteMask

variable {a b d i j k n t E : ℕ} {S T : Block} {F : Family}

/-- Bit `i` records membership of the board position `i + 1`. -/
def code : ℕ → Block → ℕ
  | 0, _ => 0
  | n+1, S => code n S ||| (if (n:ℤ)+1 ∈ S then 2^n else 0)

theorem code_lt (n : ℕ) (S : Block) : code n S < 2^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) (Nat.lt_succ_self n)
    rw [code]
    apply Nat.or_lt_two_pow (ih.trans h)
    split
    · exact h
    · exact pow_pos (by decide) _

theorem bit_code (n i : ℕ) (S : Block) :
    (code n S).testBit i = true ↔ i < n ∧ (i:ℤ)+1 ∈ S := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code, Nat.testBit_or, Bool.or_eq_true, ih]
    by_cases h : n = i
    · subst n
      by_cases h' : (i:ℤ)+1 ∈ S <;> simp [h', Nat.zero_testBit]
    · by_cases h' : (n:ℤ)+1 ∈ S <;>
        simp [h', Nat.zero_testBit, h, show i < n+1 ↔ i < n by omega]

theorem code_inj (hs : S ⊆ board n) (ht : T ⊆ board n)
    (h : code n S = code n T) : S = T := by
  have aux : ∀ X Y : Block, X ⊆ board n → code n X = code n Y → X ⊆ Y := by
    intro X Y hx he x hmem
    obtain ⟨h₁,h₂⟩ := mem_board.mp (hx hmem)
    let i := (x - 1).toNat
    have hi : (i:ℤ)+1 = x := by unfold i; omega
    have hz : (code n X).testBit i = true := (bit_code n i X).mpr ⟨by omega, hi.symm ▸ hmem⟩
    rw [he, bit_code, hi] at hz
    exact hz.2
  exact Subset.antisymm (aux _ _ hs h) (aux _ _ ht h.symm)

theorem code_inter (n : ℕ) (S T : Block) : code n (S ∩ T) = code n S &&& code n T := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [Nat.testBit_and, bit_code, and_assoc, and_left_comm]

/-- A bounded universal check. -/
def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && allBelow n p

theorem allBelow_sound {p : ℕ → Bool} (h : allBelow n p = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h.2 hi
    · exact h.1

def seq (a d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => seq a d k ||| (1 <<< (a + k*d))

theorem bit_seq (a d k i : ℕ) :
    (seq a d k).testBit i = true ↔ ∃ j < k, a + j*d = i := by
  induction k with
  | zero => simp [seq]
  | succ k ih =>
    rw [seq, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
      · exact .inl ⟨j,hj,h⟩
      · exact .inr h

theorem code_seq (a d k : ℕ) (h : a + k*d < n) :
    code n (seqAP ((a:ℤ)+1) d (k+1)) = seq a d (k+1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [bit_code,bit_seq,mem_seqAP]
  constructor
  · rintro ⟨-,j,hj,h⟩
    exact ⟨j,hj,by exact_mod_cast (show (a:ℤ) + (j:ℤ)*d = i by omega)⟩
  · rintro ⟨j,hj,rfl⟩
    have := Nat.mul_le_mul_right d (Nat.le_of_lt_succ hj)
    exact ⟨by omega,j,hj, by push_cast; omega⟩

def table (n t : ℕ) : Bool :=
  allBelow n fun a => allBelow n fun d => allBelow n fun k =>
    decide (n ≤ a + k * (d+1)) || t.testBit (seq a (d+1) (k+1))

theorem table_sound (hh : table n t = true) (hs : S ⊆ board n) (hap : AP S) :
    t.testBit (code n S) = true := by
  obtain ⟨d,hd⟩ := hap
  obtain ⟨k,hk,h⟩ := hd.exact
  have hp := hd.pos
  have hlo := mem_board.mp (hs (lo_mem hd.ne))
  have hhi := mem_board.mp (hs (hi_mem hd.ne))
  let a := (lo S - 1).toNat
  have ha : (a:ℤ)+1 = lo S := by unfold a; omega
  have hp' : a + k*d < n := by
    exact_mod_cast (show (a:ℤ)+(k:ℤ)*d < n by omega)
  have hk' : k < n := by
    have := Nat.mul_le_mul_left k hp
    omega
  rw [h, ← ha, code_seq a d k hp']
  have hh' := allBelow_sound (p := fun a => allBelow n fun d => allBelow n fun k =>
      decide (n ≤ a + k * (d+1)) || t.testBit (seq a (d+1) (k+1))) hh
      (show a < n by omega)
  by_cases h0 : k = 0
  · subst k
    have hx := allBelow_sound (allBelow_sound hh' (show 0 < n by omega)) hk'
    simpa [seq, show ¬ n ≤ a by omega] using hx
  · have hd' : d ≤ n := by
      have := Nat.mul_le_mul_right d (show 1 ≤ k by omega)
      omega
    have hx := allBelow_sound (allBelow_sound hh' (show d-1 < n by omega)) hk'
    simpa [Nat.sub_add_cancel hp, show ¬ n ≤ a + k*d by omega] using hx

/-- The adjacency matrix has m bits per row. Its diagonal can be omitted. -/
def row (m E i : ℕ) : ℕ := E >>> (i*m)

def edges (m t E : ℕ) : Bool :=
  allBelow m fun i => allBelow m fun j =>
    i == j || !t.testBit (i &&& j) || (row m E i).testBit j

def Clique (n E : ℕ) (F : Family) : Prop :=
  ∀ ⦃S⦄, S ∈ F → ∀ ⦃T⦄, T ∈ F → S ≠ T →
    code n S ≠ code n T ∧ (row (2^n) E (code n S)).testBit (code n T) = true

theorem edges_sound (hh : table n t = true) (he : edges (2^n) t E = true)
    (hf : Good F) (hb : Inside n F) : Clique n E F := by
  intro S hs T ht hst
  have hs' := hb hs
  have ht' := hb ht
  have hp := table_sound hh (Subset.trans inter_subset_left hs') (hf hs ht hst)
  rw [code_inter] at hp
  have hne : code n S ≠ code n T := fun h => hst (code_inj hs' ht' h)
  unfold edges at he
  have hx := allBelow_sound (allBelow_sound he (code_lt n S)) (code_lt n T)
  exact ⟨hne,by simpa [hp,hne] using hx⟩

end FiniteMask

end
end Conjectures.Erdos272
