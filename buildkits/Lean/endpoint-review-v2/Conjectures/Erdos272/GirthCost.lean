module

public import Conjectures.Erdos272.GirthSlot

/-! Retaining the additional payment on step one in the sum over all steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {F : Family} {n t : ℕ} {c : ℤ} {cost fee : ℕ → ℕ}

open scoped Classical

theorem girth_slots (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 3 ≤ n) (hu : n ≤ 574) (ht0 : 1 ≤ t) (hfee : 1350 ≤ fee 1)
    (ht : t ≤ 12) (hA : Limited F c t) (hr : Right F c)
    (hp : ∀ d ∈ Icc 1 n, RootedEstimate n d (cost d))
    (hm : ∀ d ∈ Icc 1 t, MixedEstimate n d (fee d)) :
    ∃ (K : ℕ → Pool) (A : ℕ → Family),
      Slots n F c (Icc 1 n) K A ∧ ∀ d ∈ Icc 1 n,
      21*(byStep (regular F) d).card + 20*(A d).card + (if d = 1 then 3*(WorstPoint.ordinary F).card else 0) ≤
        20*(K d).card + cost d + (if d ≤ t then fee d else 0) + 21*bill F c d + (if d = 1 then 7050 else 0) := by
  have one : ∀ d, ∃ (K : Pool) (A : Family), d ∈ Icc 1 n →
      Slot n F c d K A ∧ (∀ e ∈ K, ¬Blocked (blocks F c) d) ∧
      21*(byStep (regular F) d).card + 20*A.card + (if d = 1 then 3*(WorstPoint.ordinary F).card else 0) ≤
        20*K.card + cost d + (if d ≤ t then fee d else 0) + 21*bill F c d + (if d = 1 then 7050 else 0) := by
    intro d
    by_cases hd : d ∈ Icc 1 n
    · by_cases he : d = 1
      · subst d
        have ha : Aligned F c 1 := by intro S _;simp [OnGrid]
        obtain ⟨K,A,slot,pay⟩ := aligned_full hf hb hc hn hu ha hr
        refine ⟨K,A,fun _ => ⟨slot,?_,?_⟩⟩
        · rintro _ _ ⟨m,hm,hm'⟩
          have hx := (allowed_blocks F c).1 hm
          have := Nat.eq_one_of_dvd_one hm'
          subst m
          exact (by decide : 1 ∉ choices) hx
        · simp only [ite_true,ite_eq_left ht0,WorstPoint.ordinary]
          omega
      simp only [ite_eq_right he,add_zero]
      by_cases hb' : Blocked (blocks F c) d
      · refine ⟨∅,∅,fun _ => ⟨empty_slot ..,by simp,?_⟩⟩
        rw [bill,ite_eq_left hb',card_empty,card_empty]
        omega
      · have ha : Aligned F c d := by
          by_contra hna
          exact hb' (blocked_not_aligned hf hA ht hna)
        have hpos := (mem_Icc.mp hd).1
        obtain ⟨K,A,slot,hpay⟩ := aligned_slot hf hb hc hpos ha hr hA (hp d hd)
          (fun hle => hm d (mem_Icc.mpr ⟨hpos,hle⟩))
        exact ⟨K,A,fun _ => ⟨slot,fun _ _ => hb',hpay.trans (Nat.le_add_right ..)⟩⟩
    exact ⟨∅,∅,fun h => (hd h).elim⟩
  choose K A h using one
  exact ⟨K,A,⟨fun d hd => (h d hd).1,fun d hd => (h d hd).2.1⟩,
    fun d hd => (h d hd).2.2⟩

theorem girth_right (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 3 ≤ n) (hu : n ≤ 574) (ht0 : 1 ≤ t) (hfee : 1350 ≤ fee 1)
    (ht : t ≤ 12) (ht' : t ≤ n) (hA : Limited F c t) (hr : Right F c)
    (hp : ∀ d ∈ Icc 1 n, RootedEstimate n d (cost d))
    (hm : ∀ d ∈ Icc 1 t, MixedEstimate n d (fee d)) (hbal : Balance n F c) :
    20*(source F c).card + 21*(regular F).card + 3*(WorstPoint.ordinary F).card ≤
      20*(n-1).choose 2 + (∑ d ∈ Icc 1 n, cost d) + (∑ d ∈ Icc 1 t, fee d) + 7050 := by
  obtain ⟨K,A,h,rate⟩ := girth_slots hf hb hc hn hu ht0 hfee ht hA hr hp hm
  have hs := sum_le_sum rate
  have he : (Icc 1 n).filter (fun d => d ≤ t) = Icc 1 t := by
    ext d
    simp only [mem_filter,mem_Icc]
    omega
  have he' : (Icc 1 n).filter (fun d => d = 1) = {1} := by
    ext d
    simp only [mem_filter,mem_Icc,mem_singleton]
    omega
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, he, he',sum_singleton, ← steps_count hb] at hs
  have ha := h.total hf hb hc
  unfold Balance at hbal
  omega

end ReserveGrid

end
end Conjectures.Erdos272



