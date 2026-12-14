module

public import Conjectures.Erdos272.DescentDiscount

/-! Evaluating an upper bound for the charge at any one separation. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Descent
open scoped Classical
open ClipCalc (Profile Represents)
open RayErrors

variable {n p j M g Q E t : ℕ}

/-- Remove every copy of one prime. -/
def peel (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,n => (0,n)
  | f+1,n => if n%p=0 then
      let z := peel p f (n/p)
      (z.1+1,z.2)
    else (0,n)

theorem peel_sound (hp : 2 ≤ p) (hn : 0 < n) (hf : n ≤ j) :
    n = p^(peel p j n).1 * (peel p j n).2 ∧ ¬ p ∣ (peel p j n).2 := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    rw [peel]
    split
    next hd =>
      have he := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
      have h : 0 < n/p :=
        Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hd)) hn
      have hl := Nat.div_lt_self hn (by omega : 1 < p)
      obtain ⟨ht,hv⟩ := ih h (by omega)
      exact ⟨by dsimp only; rw [pow_succ',mul_assoc,← ht,he],hv⟩
    next hd =>
      exact ⟨by simp,fun h => hd (Nat.mod_eq_zero_of_dvd h)⟩

def factor : ℕ → ℕ → ℕ → Profile
  | 0,_,_ => []
  | f+1,p,n =>
      if n ≤ 1 then [] else if n < p*p then [(n,1)]
      else if n%p=0 then
        let z := peel p n n
        (p,z.1)::factor f (advance p) z.2
      else factor f (advance p) n

theorem factor_sound (hf : n+1 ≤ p+j) (hn : 0 < n) (hp : 2 ≤ p) (ho : p=2 ∨ p%2=1)
    (h : Rough p n) : Represents (factor j p n) n := by
  induction j generalizing n p with
  | zero =>
    have h1 : n = 1 := by
      by_contra he
      have hm := Nat.minFac_prime he
      have := h _ hm (Nat.minFac_dvd n)
      have := Nat.le_of_dvd hn (Nat.minFac_dvd n)
      omega
    rw [h1,factor]
    exact .one
  | succ j ih =>
    rw [factor]
    split
    next hl =>
      rw [show n=1 by omega]
      exact .one
    next hl =>
      have hmf := Nat.minFac_prime (show n ≠ 1 by omega)
      have hle := h n.minFac hmf (Nat.minFac_dvd n)
      split
      next ht =>
        have hp' : n.Prime := by
          by_contra hnp
          have hk := Nat.minFac_sq_le_self hn hnp
          rw [sq] at hk
          exact (not_lt_of_ge ((Nat.mul_le_mul hle hle).trans hk)) ht
        have hi := Represents.cons (e:=1) hp' hp'.not_dvd_one hp'.two_le le_rfl Represents.one
        simpa only [pow_one,mul_one] using hi
      next ht =>
        have ha : p+1 ≤ advance p := by unfold advance; split <;> omega
        have hv : advance p = 2 ∨ advance p % 2 = 1 := by unfold advance; split <;> omega
        have nextRough (m : ℕ) (hm : m ∣ n) (hm' : ¬ p ∣ m) : Rough (advance p) m := by
          intro q hq hqm
          have hq' := h q hq (dvd_trans hqm hm)
          have hne : p ≠ q := by rintro rfl; contradiction
          have he := hq.eq_two_or_odd
          unfold advance
          split <;> omega
        split
        next hd =>
          have hpn := Nat.dvd_of_mod_eq_zero hd
          have he : n.minFac = p := le_antisymm (Nat.minFac_le_of_dvd hp hpn) hle
          have hpp : p.Prime := he ▸ hmf
          obtain ⟨hi,hj⟩ := peel_sound hp hn le_rfl
          have hd' : (peel p n n).2 ∣ n := ⟨(p^(peel p n n).1),by rw [mul_comm]; exact hi⟩
          have hl' := Nat.le_of_dvd hn hd'
          have hu := ih (p:=advance p) (by omega) (Nat.pos_of_dvd_of_pos hd' hn)
            (advance_ge p) hv (nextRough _ hd' hj)
          conv => rhs; rw [hi]
          exact Represents.cons hpp hj hp le_rfl hu
        next hd =>
          exact ih (by omega) hn (advance_ge p) hv
            (nextRough n (dvd_refl _) (fun h => hd (Nat.mod_eq_zero_of_dvd h)))

def estimate (M t g : ℕ) :=
  SharpClip.evaluate t (M-g) (factor g 2 g) 0 1 1 (fun _ => 0)

theorem estimate_bound (hg : 0 < g) (hn : n ≤ M) :
    SharpClip.clippedFee t (n-g) g ≤ estimate M t g :=
  SharpClip.bound (factor_sound (by omega : g+1 ≤ 2+g) hg (by decide)
    (by decide) (fun _ hp _ => hp.two_le)) (Nat.sub_le_sub_right hn _)

end PairRay.Descent
end
end Conjectures.Erdos272
