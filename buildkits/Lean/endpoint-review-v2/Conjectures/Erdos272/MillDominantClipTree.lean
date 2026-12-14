module

public import Conjectures.Erdos272.MillDominantClipPower
public import Conjectures.Erdos272.ReduceClippedProfile

/-! Bounding the exact prime fees by compressed prime-power profiles. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

namespace SharpClip

variable {L K j i k w A C m V W : ℕ}

open ClipCalc (Profile Represents totalTo totalTo_eq)

def evaluate (t L : ℕ) : Profile → ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ
  | [], A, V, C, f => max (missingFee t A) (f C - V)
  | (K,e)::s, A, V, C, f =>
      evaluate t L s A V (C*K^e) f +
      totalTo (fun i => evaluate t L s (A+1) (V*(K^i*(K-1))) (C*K^(e-(i+1)))
        (extra t L K f)) e

theorem cost {s : Profile} {f : ℕ → ℕ} (h : Represents s m) (hf : Falling f) (hC : 0 < C) :
    total t L A V C f m ≤ evaluate t L s A V C f := by
  induction h generalizing A V C f with
  | one => simp [total,evaluate,primeCost]
  | cons hp hn hK hk _ ih =>
    rw [evaluate,totalTo_eq]
    apply (step hf hp hn hK hk hC).trans
    exact Nat.add_le_add (ih hf (by positivity))
      (sum_le_sum (fun _ _ => ih (hf.extra (by omega)) (by positivity)))

theorem bound {s : Profile} {L' : ℕ} (h : Represents s m) (hl : L' ≤ L) :
    clippedFee t L' m ≤ evaluate t L s 0 1 1 (fun _ => 0) := by
  apply le_trans _ (cost h (fun _ _ => le_rfl) (by decide : 0 < 1))
  simp only [clippedFee,charge,total,zero_add,one_mul]
  apply sum_le_sum
  intro u hu
  exact max_le_max le_rfl (tsub_le_tsub (prime_mono hl le_rfl
    (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hu))
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2))) le_rfl)

open RayErrors

variable {M T : ℕ} {B : ℕ → ℕ} {s : Profile}

def tests (M : ℕ) (B : ℕ → ℕ) (V : ℕ) (s : Profile) : ℕ → Bool
  | 0 => true
  | i+1 => decide (evaluate i (M-V) s 0 1 1 (fun _ => 0) ≤ B i*i) && tests M B V s i

theorem test_bound (h : tests M B V s T = true) (ht : t < T) :
    evaluate t (M-V) s 0 1 1 (fun _ => 0) ≤ B t*t := by
  induction T with
  | zero => omega
  | succ j ih =>
    rw [tests,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|hh
    · exact of_decide_eq_true h.1
    exact ih h.2 hh

def walk (M : ℕ) (B : ℕ → ℕ) (T : ℕ) : ℕ → ℕ → ℕ → ℕ → Profile → Bool
  | 0, _, _, _, _ => false
  | fuel+1, L, e, V, s =>
    tests M B V s T &&
    if M < V*L^e then true
    else walk M B T fuel (advance L) 1 (V*L^e) (s++[(L,e)]) &&
      walk M B T fuel L (e+1) V s

def complete (M : ℕ) (B : ℕ → ℕ) (T V : ℕ) (s : Profile) (m : ℕ) : Prop :=
  ∃ s' W, Represents s' m ∧ W ≤ V*m ∧ tests M B W (s++s') T = true

def valid (M : ℕ) (B : ℕ → ℕ) (T L e V : ℕ) (s : Profile) : Prop :=
  tests M B V s T = true ∧
  ∀ p k r : ℕ, p.Prime → L ≤ p → e ≤ k → ¬ p ∣ r → Rough (advance L) r →
    V*(p^k*r) ≤ M → complete M B T V s (p^k*r)

theorem valid.sound (hg : valid M B T L 1 V s) (hL : 2 ≤ L) (hm : Rough L m)
    (hne : m ≠ 0) (hM : V*m ≤ M) : complete M B T V s m := by
  by_cases h1 : m = 1
  · exact ⟨[],V,by rw [h1]; exact .one,by simp [h1],by simpa using hg.1⟩
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime h1
  have hd : p ∣ m := Nat.minFac_dvd m
  have hv := hm p hp hd
  obtain ⟨e,r,hn,hr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hne p hp.ne_one
  have he : 1 ≤ e := by
    by_contra! hu
    rw [show e = 0 by omega,pow_zero,one_mul] at hr
    exact hn (hr ▸ hd)
  have hr' : Rough (advance L) r := by
    intro q hq hqr
    have hqm : q ∣ m := hr.symm ▸ dvd_mul_of_dvd_right hqr (p^e)
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqm
    have hne : p ≠ q := by rintro rfl; contradiction
    have h2 := hp.eq_two_or_odd
    have h3 := hq.eq_two_or_odd
    unfold advance
    split <;> omega
  rw [hr] at hM ⊢
  exact hg.2 p e r hp hv he hn hr' hM

theorem walk_sound (fuel : ℕ) (hL : 2 ≤ L) (he : 1 ≤ e)
    (hw : walk M B T fuel L e V s = true) : valid M B T L e V s := by
  induction fuel generalizing L e V s with
  | zero => simp [walk] at hw
  | succ i ih =>
    rw [walk,Bool.and_eq_true] at hw
    refine ⟨hw.1,?_⟩
    intro p k r hp hl hk hr hR hM
    have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero _)
    have hpw : L^e ≤ p^k :=
      (Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right hp.pos hk)
    have hu : V*L^e ≤ M := (Nat.mul_le_mul_left V
      (hpw.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hr0)))).trans hM
    have h := hw.2
    rw [ite_eq_right (not_lt.mpr hu),Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hk with rfl|hh
    · have hs : V*L^e*r ≤ V*(p^e*r) := by
        rw [← mul_assoc V]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V hpw)
      obtain ⟨f,W,hf,hW,ht⟩ :=
        (ih (advance_ge L) (by decide : 1 ≤ 1) h.1).sound (advance_ge L) hR hr0 (hs.trans hM)
      refine ⟨(L,e)::f,W,.cons hp hr hL hl hf,hW.trans hs,?_⟩
      simpa using ht
    exact (ih hL (by omega : 1 ≤ e+1) h.2).2 p k r hp hl hh hr hR hM

theorem checked_bound {fuel : ℕ} (h : walk M B T fuel 2 1 1 [] = true) (hg : g ≤ n)
    (hn : n ≤ M) (ht : t < T) : clippedFee t (n-g) g ≤ B t*t := by
  by_cases h0 : g=0
  · simp [h0,clippedFee]
  have hv := walk_sound fuel (by decide) (by decide) h
  obtain ⟨s,W,hs,hW,htest⟩ := hv.sound (by decide) (fun _ hp _ => hp.two_le) h0
    (by rw [one_mul]; exact hg.trans hn)
  rw [one_mul] at hW
  rw [List.nil_append] at htest
  exact (bound hs (by omega : n-g ≤ M-W)).trans (test_bound htest ht)



end SharpClip

end PairRay


end
end Conjectures.Erdos272
