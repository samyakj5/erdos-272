module

public import Conjectures.Erdos272.Ramp23Slot
public import Conjectures.Erdos272.Rate23Sum

/-! Reserve inequality for a board with all off-root progressions on the first 8 steps. -/

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Ramp23
open Finset
noncomputable section
open scoped Classical

variable {F : Family} {c : ℤ} {n t : ℕ}

set_option maxHeartbeats 4600000 in
theorem direction (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 300 ≤ n) (hu : n ≤ 574) (ht : t ≤ 8) (hA : Limited F c t) (hr : Right F c) :
    20*(source F c).card + 23*(regular F).card ≤
      20*(n-1).choose 2 + 37*n + 2070*t := by
  have one : ∀ d, ∃ (K : Pool) (A : Family), d ∈ Icc 1 n →
      Slot n F c d K A ∧ (∀ e ∈ K, ¬Blocked (blocks F c) d) ∧
      23*(byStep (regular F) d).card + 20*A.card ≤
        20*K.card + Rate23.charge n d + (if d ≤ t then 2070 else 0) + 23*bill F c d := by
    intro d
    by_cases hd : d ∈ Icc 1 n
    · by_cases hb' : Blocked (blocks F c) d
      · refine ⟨∅,∅,fun _ => ⟨empty_slot ..,by simp,?_⟩⟩
        rw [bill,ite_eq_left hb',card_empty,card_empty]
        omega
      have ha : Aligned F c d := by
        by_contra hna
        exact hb' (blocked_not_aligned hf hA (by omega) hna)
      have hpos := (mem_Icc.mp hd).1
      obtain ⟨K,A,slot,hpay⟩ := aligned hf hb hc hpos ha hr hA hn hu ht
      exact ⟨K,A,fun _ => ⟨slot,fun _ _ => hb',hpay.trans (Nat.le_add_right ..)⟩⟩
    exact ⟨∅,∅,fun h => (hd h).elim⟩
  choose K A h using one
  have slots : Slots n F c (Icc 1 n) K A :=
    ⟨fun d hd => (h d hd).1,fun d hd => (h d hd).2.1⟩
  have hs := sum_le_sum (s:=Icc 1 n) (fun d hd => (h d hd).2.2)
  have he : (Icc 1 n).filter (fun d => d ≤ t) = Icc 1 t := by
    ext d
    simp only [mem_filter,mem_Icc]
    omega
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, he,sum_const,Nat.card_Icc,Nat.add_sub_cancel,
    smul_eq_mul, ← steps_count hb] at hs
  have ha := slots.total hf hb hc
  have hbal := balance hf hb hc hn ht hA
  have hfee := Rate23.total (by omega : 1 ≤ n)
  unfold Balance at hbal
  omega

theorem weighted (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 300 ≤ n) (hu : n ≤ 574) (ht : t ≤ 8) (hA : Limited F c t) :
    20*(crooked (through F c)).card + 23*(regular F).card ≤
      20*(n-1).choose 2 + 37*n + 2070*t := by
  change 20*(source F c).card + _ ≤ _
  rcases orientation hf n c with hr|hr
  · exact direction hf hb hc hn hu ht hA hr
  · have h := direction (hf.reverse n) hb.reverse (mirror_board.mpr hc) hn hu ht (hA.reverse n) hr
    rwa [source_reverse,regular_reverse,reflect_card,reflect_card] at h

end
end Conjectures.Erdos272.ReserveGrid.Ramp23


