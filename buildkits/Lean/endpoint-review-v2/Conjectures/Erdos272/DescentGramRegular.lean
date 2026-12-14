module

public import Conjectures.Erdos272.DescentGramSplit
public import Conjectures.Erdos272.ReduceRegular24

/-! Charge every member in the bottom layer once when the incidence estimate is available. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint.Gram
open scoped Classical
open Holes
variable {n N k j P : ℕ} {F G : Family} {B Y : Block} {c u : ℤ}

def base (n k : ℕ) := (n+1)^2 + capSum (n-1) k ((n-1)/(k-1)-1)

def checkGain (lift : Bool) (k c N : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 =>
      let n := N+j
      let L := if lift then base n (k+1) else regularCap n k
      decide (1000*L + c*n ≤ 1656*n^2) && checkGain lift k c N j

theorem gain_sound {lift : Bool} (hc : checkGain lift k P N j = true)
    (hn : N ≤ n) (hu : n < N+j) :
    1000*(if lift then base n (k+1) else regularCap n k) + P*n ≤ 1656*n^2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [checkGain,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le (by omega : n ≤ N+j) with he|he
    · subst n
      exact of_decide_eq_true hc.1
    exact ih hc.2 he

theorem Sparse.split_count {m : ℕ} (h : Sparse F n m) (w : Witness F n c B)
    (hk : 4 ≤ k) (hh : k ≤ m) :
    F.card ≤ n + (mainRows F (m+1)).card + (ordinary F).card +
      ∑ d ∈ Icc 2 ((n-1)/k), (longProgressions F (k+1) d).card := by
  let V := F.filter (fun S => m < S.card ∧ AP S ∧ 2 ≤ step S)
  have hb : F.card ≤ ((exactSize F m ∪ mainRows F (m+1)) ∪ ordinary F).card + V.card := by
    apply count_union
    intro S hS
    rcases eq_or_lt_of_le (h.large S hS) with he|he
    · exact .inl (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hS,he.symm⟩)))
    by_cases ha : AP S
    case neg => exact .inl (mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨mem_crooked.mpr ⟨hS,ha⟩,he⟩)))
    have := ha.line.pos
    by_cases hs : step S = 1
    · exact .inl (mem_union_right _ (mem_byStep.mpr
        ⟨mem_regular.mpr ⟨hS,ha,by omega⟩,hs⟩))
    exact .inr (mem_filter.mpr ⟨hS,he,ha,by omega⟩)
  refine hb.trans (Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_right h.bound _)) _))
    (count_cover _ ?_))
  intro S hS
  obtain ⟨hS,he,ha,hp⟩ := mem_filter.mp hS
  have ht := (ha.line.bounds (w.inside hS)).2.2
  have hv : step S ≤ (n-1)/k := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
    rw [Nat.mul_comm]
    have := Nat.mul_le_mul_right (step S) (show k ≤ S.card-1 by omega)
    omega
  exact ⟨step S,mem_Icc.mpr ⟨hp,hv⟩,mem_filter.mpr
    ⟨mem_byStep.mpr ⟨mem_regular.mpr ⟨hS,ha,by omega⟩,rfl⟩,by omega⟩⟩

theorem Sparse.gain {m : ℕ} (h : Sparse F n m) (w : Witness F n c B)
    (hk : 4 ≤ k) (hh : k ≤ m) (hc : checkGain true k P N j = true)
    (hn : N ≤ n) (hu : n < N+j) :
    4000*F.card + 1000*deficit n (ordinary F) + P*n ≤
      1656*n^2 + 4000*n + 4000*(mainRows F (m+1)).card := by
  obtain ⟨a,ha⟩ := w.data
  have hv := ha.atlas.eq
  have hs := h.split_count w hk hh
  have ht := sum_le_sum (s:=Icc 2 ((n-1)/k))
    (fun d hd => step_capacity w (show 2 ≤ k+1 by omega)
      (show 0 < d by have := (mem_Icc.mp hd).1; omega))
  rw [← mul_sum,← cap_eq] at ht
  have he := gain_sound hc hn hu
  simp only [ite_true,base,Nat.add_sub_cancel] at he
  omega

end WorstPoint.Gram

end
end Conjectures.Erdos272
