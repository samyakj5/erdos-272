module

public import Conjectures.Erdos272.DescentProfile

/-! Exact prime-power profiles for the revised exterior costs. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n m i j : ℕ} {S T B A W : Block} {F G : Family} {b : Bool}

open Descent (factor peel peel_sound)
open RayErrors
open ClipCalc (Profile totalTo totalTo_eq split_power)

inductive Exact : Profile → ℕ → Prop
  | one : Exact [] 1
  | cons {p e m : ℕ} {s : Profile} (hp : p.Prime) (hn : ¬ p ∣ m)
      (he : 0 < e) (hr : Exact s m) : Exact ((p,e)::s) (p^e*m)

theorem factor_sound (hf : n+1 ≤ p+j) (hn : 0 < n) (hp : 2 ≤ p) (ho : p=2 ∨ p%2=1)
    (h : Rough p n) : Exact (factor j p n) n := by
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
        have hi := Exact.cons (e:=1) hp' hp'.not_dvd_one (by decide) Exact.one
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
          have he' : 0 < (peel p n n).1 := by
            by_contra! hl
            rw [show (peel p n n).1=0 by omega,pow_zero,one_mul] at hi
            exact hj (hi ▸ hpn)
          conv => rhs; rw [hi]
          exact Exact.cons hpp hj he' hu
        next hd =>
          exact ih (by omega) hn (advance_ge p) hv
            (nextRough n (dvd_refl _) (fun h => hd (Nat.mod_eq_zero_of_dvd h)))


def profile (n : ℕ) := factor n 2 n

theorem exact_profile (hn : 0 < n) : Exact (profile n) n :=
  factor_sound (by omega : n+1 ≤ 2+n) hn (by decide) (by decide) (fun _ h _ => h.two_le)

def phi : Profile → ℕ
  | [] => 1
  | (p,e)::s => p^(e-1)*(p-1)*phi s

def weigh (f : ℕ → ℕ) : Profile → ℕ
  | [] => 0
  | (p,_)::s => f p + weigh f s

def addDivs (f : ℕ → ℕ) : Profile → ℕ → ℕ
  | [], a => f a
  | (p,e)::s, a => totalTo (fun i => addDivs f s (a*p^i)) (e+1)

variable {s : Profile}

theorem Exact.phi_eq (h : Exact s n) : phi s = n.totient := by
  induction h with
  | one => simp [phi]
  | @cons p e m s hp hm he h ih =>
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [phi,ih,Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hm).pow_left _),
      Nat.totient_prime_pow_succ hp,Nat.succ_sub_one]

theorem Exact.weigh_eq (h : Exact s n) (f : ℕ → ℕ) :
    weigh f s = ∑ p ∈ n.primeFactors, f p := by
  induction h with
  | one => simp [weigh]
  | @cons p e m s hp hm he h ih =>
    have hn : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
    have hne : p ∉ m.primeFactors := fun h => hm (Nat.dvd_of_mem_primeFactors h)
    rw [weigh,ih,Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hn,
      Nat.primeFactors_pow p he.ne',hp.primeFactors,singleton_union,sum_insert hne]

theorem Exact.wt_eq (h : Exact s n) : weigh (fun _ => 1) s = n.primeFactors.card := by
  rw [h.weigh_eq]
  simp

theorem Exact.sum_le (h : Exact s n) (f : ℕ → ℕ) (a : ℕ) :
    (∑ u ∈ n.divisors, f (a*u)) ≤ addDivs f s a := by
  induction h generalizing a with
  | one => simp [addDivs]
  | @cons p e m s hp hm he h ih =>
    apply (split_power hp e m (fun u => f (a*u))).trans
    rw [addDivs,totalTo_eq]
    apply sum_le_sum
    intro i _
    simpa only [mul_assoc] using ih (a*p^i)

end PairRay.DescentArm
end
end Conjectures.Erdos272
