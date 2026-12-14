module

public import Conjectures.Erdos272.ReduceRegular
public import Conjectures.Erdos272.ReduceRegular24

/-! A short uniform regular bound for every board of at least 2,000 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace RegularEstimate

theorem mill_head (hf : Good F) (hb : Inside (m+1) F) (hm : 2000 ≤ m) :
    2000 * (4*(∑ d ∈ Icc 1 1000, (byStep (regular F) d).card) +
        Holes.deficit (m+1) (byStep (regular F) 1)) + 15976000 ≤
      3288*m^2+60000*m := by
  let A := byStep (regular F) 1
  have ha : ∀ I ∈ A, Line I 1 := fun _ hi => byStep_line Subset.rfl hi
  obtain ⟨c,hc⟩ := Holes.atlas_of hf hb (step_sub Subset.rfl 1) ha
  have cap (d : ℕ) (hd : d ∈ Icc 1 1000) :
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
    sum_ite_eq',mem_Icc,le_refl,true_and,ite_eq_left (by decide : 1 ≤ (1000 : ℕ))] at hh
  have h1 := (floor_bound m 1).trans (Nat.mul_le_mul_right _ checked.1)
  have h2 := (floor_bound m 2).trans (Nat.mul_le_mul_right _ checked.2)
  simp only [pow_one] at h1
  unfold scale at h1 h2
  unfold A at hh
  omega

theorem mill_aux (hf : Good F) (hb : Inside (m+1) F) (hm : 2000 ≤ m) :
    4000 * (regular F).card + 1000 * Holes.deficit (m+1) (byStep (regular F) 1) ≤
      1656*(m+1)^2 := by
  have hu : Icc 1 (m/2) = Icc 1 1000 ∪ Ioc 1000 (m/2) := by ext; simp; omega
  have hd : Disjoint (Icc 1 1000) (Ioc 1000 (m/2)) := by
    rw [disjoint_left]
    intro j hj hk
    exact (not_lt_of_ge (mem_Icc.mp hj).2) (mem_Ioc.mp hk).1
  rw [truncate hf hb,hu,sum_union hd]
  have hs := mill_head hf hb hm
  have ht := tail_count hf hb (by omega : 1000 ≤ m/2)
  have ht' := Nat.div_mul_le_self (m^2) 1000
  have hm' : 2*m ≤ m^2/(m/2) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < m/2)]
    have hw : 2*(m/2) ≤ m := Nat.mul_div_le m 2
    nlinarith only [Nat.mul_le_mul_left m hw]
  have bound : 3291*m^2+54000*m ≤ 3312*(m+1)^2+15976000 := by
    have hx := Nat.mul_le_mul hm hm
    nlinarith only [hm,hx,Nat.mul_le_mul_left m hm]
  omega

end RegularEstimate

namespace WorstPoint
variable {c : ℤ}

theorem Witness.bare_mill_cap (w : Witness F n c B) :
    4*(regular F).card + Holes.deficit n (ordinary F) ≤ regularCap n 3 := by
  obtain ⟨a,ha⟩ := w.data
  have hc := ha.atlas.eq
  have hs := regular_split w (by decide : 2 ≤ (3:ℕ))
  have hv : smallProgressions F 3 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hS,hj⟩ := mem_filter.mp hS
    exact hj.not_ge (mem_regular.mp hS).2.2
  rw [hv,card_empty] at hs
  have ht := sum_le_sum (s:=Icc 2 ((n-1)/(3-1)))
    (fun d hd => step_capacity w (by decide : 2 ≤ (3:ℕ))
      (show 0 < d by have := (mem_Icc.mp hd).1; omega))
  rw [← mul_sum,← cap_eq] at ht
  unfold regularCap
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem mill2000 : checkGains 3 0 2000 1 = true := by decide +kernel

theorem Witness.regular2000 (w : Witness F n c B) (hn : 2000 ≤ n) :
    4000*(regular F).card+1000*Holes.deficit n (ordinary F) ≤ 1656*n^2 := by
  by_cases h : n = 2000
  · have hs := w.bare_mill_cap
    have hv := gain_sound mill2000 hn (by omega)
    omega
  cases n with
  | zero => omega
  | succ m => exact RegularEstimate.mill_aux w.good w.inside (by omega)

end WorstPoint

end
end Conjectures.Erdos272
