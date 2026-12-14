module

public import Conjectures.Erdos272.LiteRegular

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
theorem precise500 : ceilingSum 1 500 ≤ 679300000 ∧ ceilingSum 2 500 ≤ 164294000 := by
  decide +kernel

theorem fine_head (hf : Good F) (hb : Inside (m+1) F) (hm : 1759 ≤ m) :
    100000 * (4*(∑ d ∈ Icc 1 500, (byStep (regular F) d).card) +
        Holes.deficit (m+1) (byStep (regular F) 1)) + 398800000 ≤
      164294*m^2+2717200*m := by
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
  have h1 := (floor500 m 1).trans (Nat.mul_le_mul_right _ precise500.1)
  have h2 := (floor500 m 2).trans (Nat.mul_le_mul_right _ precise500.2)
  simp only [pow_one] at h1
  unfold scale at h1 h2
  unfold A at hh
  omega

theorem fine_aux (hf : Good F) (hb : Inside (m+1) F) (hm : 1759 ≤ m) (hu : m ≤ 1798) :
    4000 * (regular F).card + 1000 * Holes.deficit (m+1) (byStep (regular F) 1) ≤
      1656*(m+1)^2 := by
  have h1 : Icc 1 (m/2) = Icc 1 500 ∪ Ioc 500 (m/3) ∪ Ioc (m/3) (m/2) := by ext; simp; omega
  have h2 : Disjoint (Icc 1 500) (Ioc 500 (m/3)) := by rw [disjoint_left]; simp; omega
  have h3 : Disjoint (Icc 1 500 ∪ Ioc 500 (m/3)) (Ioc (m/3) (m/2)) := by
    rw [disjoint_left]; simp; omega
  rw [truncate hf hb,h1,sum_union h3,sum_union h2]
  have hs := fine_head hf hb hm
  have ht := lower_tail hf hb (t:=2) (a:=m/3) (b:=m/2) (by omega)
  have hv := lower_tail hf hb (t:=3) (a:=500) (b:=m/3) (by omega)
  have bound : 164294*m^2+3217200*m ≤ 165600*(m+1)^2+1048800000 := by
    nlinarith only [hm,Nat.mul_le_mul_left m hm]
  omega

end RegularEstimate

theorem regular1760 (hf : Good F) (hb : Inside n F) (hn : 1760 ≤ n) (hu : n ≤ 1799) :
    4000*(regular F).card+1000*Holes.deficit n (byStep (regular F) 1) ≤ 1656*n^2 := by
  cases n with
  | zero => omega
  | succ m => exact RegularEstimate.fine_aux hf hb (by omega) (by omega)

end
end Conjectures.Erdos272
