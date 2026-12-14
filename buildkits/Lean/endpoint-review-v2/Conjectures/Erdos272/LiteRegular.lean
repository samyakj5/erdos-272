module

public import Conjectures.Erdos272.ReduceRegular

/-! Sum the last two step ranges separately when counting the regular members. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace RegularEstimate

set_option maxRecDepth 8192 in
theorem checked500 : ceilingSum 1 500 ≤ 680000000 ∧ ceilingSum 2 500 ≤ 164300000 := by
  decide +kernel

theorem floor500 (m p : ℕ) :
    scale * (∑ d ∈ Icc 1 500, (m/d)^p) ≤ ceilingSum p 500 * m^p := by
  rw [ceiling_eq,mul_sum,sum_mul]
  apply sum_le_sum
  intro d hd
  have hp : 0 < d^p := pow_pos (mem_Icc.mp hd).1 _
  have h1 : scale ≤ (scale/d^p+1)*d^p := by
    rw [add_mul,one_mul]
    exact Nat.le_of_lt (Nat.lt_div_mul_add hp)
  apply (Nat.mul_le_mul_right _ h1).trans
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le _ _) _)

theorem lower_head (hf : Good F) (hb : Inside (m+1) F) (hm : 1799 ≤ m) :
    1000 * (4*(∑ d ∈ Icc 1 500, (byStep (regular F) d).card) +
        Holes.deficit (m+1) (byStep (regular F) 1)) + 3988000 ≤
      1643*m^2+27200*m := by
  let A := byStep (regular F) 1
  have ha : ∀ I ∈ A, Line I 1 := fun _ hi => byStep_line Subset.rfl hi
  obtain ⟨c,hc⟩ := Holes.atlas_of hf hb (step_sub Subset.rfl 1) ha
  have cap (d : ℕ) (hd : d ∈ Icc 1 500) :
      4*(byStep (regular F) d).card+8+(if d=1 then Holes.deficit (m+1) A else 0) ≤
      (m/d)^2 + 4*(m/d) + (if d=1 then 12 else 0) := by
    by_cases h : d=1
    · subst d
      simp only [ite_true,Nat.div_one]
      have ht := hc.eq
      change 4*A.card+8+Holes.deficit (m+1) A ≤ _
      nlinarith only [ht]
    simp only [ite_eq_right h, add_zero]
    by_cases he : (byStep (regular F) d).Nonempty
    · exact (step_cap hf hb (mem_Icc.mp hd).1 he).2
    have h2 : 2 ≤ m/d := (Nat.le_div_iff_mul_le (mem_Icc.mp hd).1).mpr (by
      have := (mem_Icc.mp hd).2
      omega)
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    omega
  have hh := sum_le_sum cap
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,Nat.card_Icc,
    sum_ite_eq',mem_Icc,le_refl,true_and,ite_eq_left (by decide : 1 ≤ (500 : ℕ))] at hh
  have h1 := (floor500 m 1).trans (Nat.mul_le_mul_right _ checked500.1)
  have h2 := (floor500 m 2).trans (Nat.mul_le_mul_right _ checked500.2)
  simp only [pow_one] at h1
  unfold scale at h1 h2
  unfold A at hh
  omega

theorem lower_tail (hf : Good F) (hb : Inside (m+1) F) {a b t : ℕ} (ha : m/(t+1) ≤ a)
     :
    4 * (∑ d ∈ Ioc a b, (byStep (regular F) d).card) ≤ (b-a)*(t^2+4*t-8) := by
  have he (d : ℕ) (hd : d ∈ Ioc a b) :
      4*(byStep (regular F) d).card ≤ t^2+4*t-8 := by
    have hu : m/d ≤ t := by
      have hw : m/(t+1) < d := lt_of_le_of_lt ha (mem_Ioc.mp hd).1
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < t+1),mul_comm] at hw
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by have := (mem_Ioc.mp hd).1; omega : 0 < d)).mpr hw)
    by_cases h : (byStep (regular F) d).Nonempty
    · have hc := (step_cap hf hb (by have := (mem_Ioc.mp hd).1; omega : 0 < d) h).2
      have := Nat.pow_le_pow_left hu 2
      omega
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero]
    omega
  have hv := sum_le_sum he
  rw [← mul_sum,sum_const,smul_eq_mul,Nat.card_Ioc] at hv
  exact hv

theorem lower_aux (hf : Good F) (hb : Inside (m+1) F) (hm : 1799 ≤ m) (hu : m ≤ 1998) :
    4000 * (regular F).card + 1000 * Holes.deficit (m+1) (byStep (regular F) 1) ≤
      1656*(m+1)^2 := by
  have h1 : Icc 1 (m/2) = Icc 1 500 ∪ Ioc 500 (m/3) ∪ Ioc (m/3) (m/2) := by ext; simp; omega
  have h2 : Disjoint (Icc 1 500) (Ioc 500 (m/3)) := by rw [disjoint_left]; simp; omega
  have h3 : Disjoint (Icc 1 500 ∪ Ioc 500 (m/3)) (Ioc (m/3) (m/2)) := by
    rw [disjoint_left]; simp; omega
  rw [truncate hf hb,h1,sum_union h3,sum_union h2]
  have hs := lower_head hf hb hm
  have ht := lower_tail hf hb (t:=2) (a:=m/3) (b:=m/2) (by omega)
  have hv := lower_tail hf hb (t:=3) (a:=500) (b:=m/3) (by omega)
  have bound : 1643*m^2+32200*m ≤ 1656*(m+1)^2+10488000 := by
    nlinarith only [hm,Nat.mul_le_mul_left m hm]
  omega

end RegularEstimate

theorem regular1800 (hf : Good F) (hb : Inside n F) (hn : 1800 ≤ n) (hu : n ≤ 1999) :
    4000*(regular F).card+1000*Holes.deficit n (byStep (regular F) 1) ≤ 1656*n^2 := by
  cases n with
  | zero => omega
  | succ m => exact RegularEstimate.lower_aux hf hb (by omega) (by omega)

end
end Conjectures.Erdos272
