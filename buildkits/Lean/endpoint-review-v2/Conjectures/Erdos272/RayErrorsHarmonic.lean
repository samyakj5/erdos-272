module

public import Conjectures.Erdos272.RayErrorsCompute

/-! A uniform bound on the sum of exception costs at one point. -/

@[expose] public section
namespace Conjectures.Erdos272.PairRay.RayErrors
open Finset
noncomputable section
open scoped BigOperators

variable {p q n d lo hi : ℕ}

def charge (n : ℕ) : ℕ :=
  (if 2 ≤ n.primeFactors.card then 1 else 0) + 2*n.primeFactors.card

/-- Trial division can be stopped at any time by using the full remaining
number as an upper bound. No completeness claim for the fuel is needed. -/
theorem tally_sound (fuel : ℕ) (hp : 2 ≤ p) (ho : p=2 ∨ p%2=1) (h : Rough p n) :
    n.primeFactors.card ≤ tally fuel p n := by
  induction fuel generalizing p n with
  | zero =>
    have hs : n.primeFactors ⊆ Icc 1 n := by
      intro q hq
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).pos,
        Nat.le_of_mem_primeFactors hq⟩
    simpa [Nat.card_Icc,tally] using card_le_card hs
  | succ fuel ih =>
    rw [tally]
    split
    · rename_i hn
      simp [Nat.primeFactors_eq_empty.mpr (show n = 0 ∨ n = 1 by omega)]
    · rename_i hn
      have hmf := Nat.minFac_prime (show n ≠ 1 by omega)
      have hle := h n.minFac hmf (Nat.minFac_dvd n)
      split
      · rename_i hr
        have hn' : n.Prime := by
          by_contra hnp
          have hk := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
          rw [sq] at hk
          exact (not_lt_of_ge ((Nat.mul_le_mul hle hle).trans hk)) hr
        simp [hn'.primeFactors]
      · split
        · rename_i hd
          have hpn := Nat.dvd_of_mod_eq_zero hd
          have he : n.minFac = p := le_antisymm (Nat.minFac_le_of_dvd hp hpn) hle
          have hpp : p.Prime := he ▸ hmf
          have hn' : n/p ≠ 0 := by
            have := Nat.mul_div_cancel' hpn
            intro hz
            rw [hz,mul_zero] at this
            omega
          have hh : Rough p (n/p) :=
            fun q hq hqn => h q hq (dvd_trans hqn (Nat.div_dvd_of_dvd hpn))
          have hw := ih hp ho hh
          have hu := Nat.primeFactors_mul hpp.ne_zero hn'
          rw [Nat.mul_div_cancel' hpn,hpp.primeFactors] at hu
          rw [hu]
          split
          · rename_i hx
            have hmem := Nat.mem_primeFactors.mpr ⟨hpp,Nat.dvd_of_mod_eq_zero hx,hn'⟩
            rw [singleton_union,insert_eq_of_mem hmem,add_zero]
            exact hw
          · exact (card_union_le _ _).trans (by rw [card_singleton]; omega)
        · rename_i hd
          apply ih (advance_ge _) (by unfold advance; split <;> omega)
          intro q hq hqn
          have hle' := h q hq hqn
          have hneq : p ≠ q := by
            rintro rfl
            exact hd (Nat.mod_eq_zero_of_dvd hqn)
          have hq' := hq.eq_two_or_odd
          unfold advance
          split <;> omega

theorem charge_tally (d : ℕ) : charge d ≤ tallyCost d := by
  have h := tally_sound 55 (by decide : 2 ≤ 2) (by decide)
    (show Rough 2 d from fun _ h _ => h.two_le)
  dsimp only [charge,tallyCost]
  split_ifs <;> omega

theorem many_factors {k : ℕ} (h : 13 ≤ k) : 200*(1+2*k) ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

theorem tail_charge (hd : 5000 ≤ d) : 200*charge d ≤ d := by
  by_cases h : 13 ≤ d.primeFactors.card
  · apply le_trans _ (le_trans (many_factors h) _)
    · unfold charge
      split <;> omega
    · have hw : ∀ q ∈ d.primeFactors, 2 ≤ q :=
        fun _ hq => (Nat.prime_of_mem_primeFactors hq).two_le
      have hs := (prod_le_prod hw).trans
        (Nat.le_of_dvd (by omega : 0 < d) (Nat.prod_primeFactors_dvd d))
      simpa only [prod_const] using hs
  · unfold charge
    split <;> omega

theorem fee_bound (hd : 0 < d) (hl : 0 < lo) (hn : lo ≤ n)
    (hh : hi = 0 ∨ n ≤ hi) : scale*(n/d) ≤ fee lo hi d*n := by
  have hx : scale*(n/d) ≤ (scale/d+1)*n := by
    have h1 : scale ≤ (scale/d+1)*d := by
      rw [add_mul,one_mul]
      exact Nat.le_of_lt (Nat.lt_div_mul_add hd)
    apply (Nat.mul_le_mul_right _ h1).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  unfold fee
  split
  · exact hx
  · rename_i hz
    have hhi := hh.resolve_left hz
    have hy : scale*(n/d) ≤ (hi/d*scale/lo+1)*n := by
      apply le_trans _ (Nat.mul_le_mul_left _ hn)
      rw [add_mul,one_mul,mul_comm scale]
      apply (Nat.mul_le_mul_right _ (Nat.div_le_div_right hhi)).trans
      exact Nat.le_of_lt (Nat.lt_div_mul_add hl)
    exact (le_total (scale/d+1) (hi/d*scale/lo+1)).elim
      (fun h => by rw [min_eq_left h]; exact hx) (fun h => by rw [min_eq_right h]; exact hy)

theorem prefix_eq (lo hi m : ℕ) : prefixSum lo hi m =
    ∑ d ∈ Icc 1 m, tallyCost d * fee lo hi d := by
  induction m with
  | zero => simp [prefixSum]
  | succ m ih => rw [sum_Icc_succ_top (by omega),prefixSum,ih]

theorem prefix_band (hn : 5000 ≤ n) :
    ∃ lo hi, 0 < lo ∧ lo ≤ n ∧ (hi = 0 ∨ n ≤ hi) ∧
    prefixSum lo hi 5000 ≤ 1500*n+25000000 := by
  obtain ⟨a,b,c,d,e⟩ := closed_checks
  by_cases h1 : n ≤ 5100
  · exact ⟨5000,5100,by decide,hn,.inr h1,a.trans (by omega)⟩
  by_cases h2 : n ≤ 5300
  · exact ⟨5100,5300,by decide,by omega,.inr h2,b.trans (by omega)⟩
  by_cases h3 : n ≤ 5700
  · exact ⟨5300,5700,by decide,by omega,.inr h3,c.trans (by omega)⟩
  by_cases h4 : n ≤ 6500
  · exact ⟨5700,6500,by decide,by omega,.inr h4,d.trans (by omega)⟩
  exact ⟨6500,0,by decide,by omega,.inl rfl,e.trans (by omega)⟩

theorem prefix_bound (hn : 5000 ≤ n) :
    scale * (∑ d ∈ Icc 1 5000, charge d * (n/d)) ≤ (1500*n + 25000000)*n := by
  obtain ⟨lo,hi,hl,hn',hh,hc⟩ := prefix_band hn
  apply le_trans _ (Nat.mul_le_mul_right n hc)
  rw [prefix_eq,mul_sum,sum_mul]
  apply sum_le_sum
  intro d hd
  rw [mul_left_comm,mul_assoc]
  exact Nat.mul_le_mul (charge_tally _) (fee_bound (mem_Icc.mp hd).1 hl hn' hh)

theorem tail_bound (n : ℕ) :
    scale * (∑ d ∈ Ioc 5000 n, charge d * (n/d)) ≤ (n-5000)*(5000*n) := by
  have ht (d : ℕ) (hd : d ∈ Ioc 5000 n) : scale * (charge d * (n/d)) ≤ 5000*n := by
    have h := tail_charge (mem_Ioc.mp hd).1.le
    rw [show scale=5000*200 by decide,mul_assoc,← mul_assoc 200]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le _ _))
  rw [mul_sum]
  simpa only [sum_const,Nat.card_Ioc,smul_eq_mul] using sum_le_sum ht

theorem harmonic (hn : 5000 ≤ n) : (∑ d ∈ Icc 1 n, charge d * (n/d)) ≤ 65*n^2/10000 := by
  have hu : Icc 1 n = Icc 1 5000 ∪ Ioc 5000 n := by ext; simp; omega
  have hd : Disjoint (Icc 1 5000) (Ioc 5000 n) := by
    rw [disjoint_left]
    intro j hj hk
    exact (not_lt_of_ge (mem_Icc.mp hj).2) (mem_Ioc.mp hk).1
  have hx := Nat.add_le_add (prefix_bound hn) (tail_bound n)
  have he : (1500*n + 25000000)*n+(n-5000)*(5000*n) = 6500*n^2 := by
    have h := Nat.sub_add_cancel hn
    nlinarith [congrArg (fun x => x*n) h]
  rw [he, ← mul_add] at hx
  rw [hu,sum_union hd]
  unfold scale at hx
  omega

end
end Conjectures.Erdos272.PairRay.RayErrors
