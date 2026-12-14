module

public import Conjectures.Erdos272.ReduceRegular24Short

/-! The number of grid intervals containing a fixed pivot and meeting a length threshold. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace WorstPoint

variable {x y z a c u : ℤ} {d e k L M r v w n j i m : ℕ} {S T B Y : Block} {F G : Family}

def spanCount (w i : ℕ) := min (i+1) (w+1-i)

theorem sum_span : ∀ w : ℕ, 4*(∑ i ∈ range (w+1), spanCount w i) ≤ (w+2)^2
  | 0 => by decide
  | 1 => by decide
  | w+2 => by
    have hstep (i : ℕ) (hi : i ∈ range (w+1)) :
        spanCount (w+2) (i+1) = spanCount w i + 1 := by
      have := mem_range.mp hi
      unfold spanCount
      omega
    have hs := sum_congr rfl hstep
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_range,mul_one] at hs
    rw [sum_range_succ,sum_range_succ',hs]
    have h0 : spanCount (w+2) 0 = 1 := by unfold spanCount; omega
    have h1 : spanCount (w+2) (w+2) = 1 := by unfold spanCount; omega
    rw [h0,h1]
    nlinarith only [sum_span w]

theorem count_triangle (j : ℕ) : 2*(∑ i ∈ range j, (i+1)) = j*(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    nlinarith only [ih]

theorem split_range {f : ℕ → ℕ} (hj : j ≤ w) :
    ∑ i ∈ Icc j w, f i + ∑ i ∈ range j, f i = ∑ i ∈ range (w+1), f i := by
  have hs : range j ⊆ range (w+1) := range_mono (by omega)
  have he : Icc j w = range (w+1) \ range j := by ext; simp; omega
  rw [he,sum_sdiff hs]

def capacity (k w : ℕ) :=
  if w+1 < k then 0
  else if 2*k ≤ w+4 then (w+2)^2-2*k*(k-1)
  else 2*(w+2-k)*(w+3-k)

theorem interval_count (hk : 1 ≤ k) (w : ℕ) :
    4*(∑ i ∈ Icc (k-1) w, spanCount w i) ≤ capacity k w := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
  unfold capacity
  split
  · rw [Icc_eq_empty_of_lt (by omega : w < j)]
    simp
  next hw =>
    have hl : j ≤ w := by omega
    split
    next h =>
      have hp (i : ℕ) (hi : i ∈ range j) : spanCount w i = i+1 := by
        have := mem_range.mp hi
        unfold spanCount
        omega
      have he := split_range (f:=spanCount w) hl
      rw [sum_congr rfl hp] at he
      rw [Nat.add_sub_cancel]
      have hh : 4*(∑ i ∈ Icc j w, spanCount w i)+2*(j+1)*j ≤ (w+2)^2 := by
        linarith only [he,sum_span w,count_triangle j]
      omega
    have he := split_range (f:=fun i => i+1) hl
    have h1 (i : ℕ) (_ : i ∈ Icc j w) :
        spanCount w i + (i+1) ≤ w+2 := by
      have := (mem_Icc.mp ‹i ∈ Icc j w›).2
      unfold spanCount
      omega
    have hi := sum_le_sum h1
    rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc] at hi
    have h2 : w+2-(j+1)=w+1-j := by omega
    have h3 : w+3-(j+1)=(w+1-j)+1 := by omega
    rw [h2,h3]
    have hp := Nat.sub_add_cancel (show j ≤ w+1 by omega)
    have h4 := congrArg (fun z => z^2) hp
    nlinarith only [he,count_triangle j,count_triangle (w+1),hi,hp,h4,
      congrArg (fun z => (w+1-j)*z) hp]

theorem pivot_length (h : Slice G c d) (hb : Inside (m+1) G) (hd : 0 < d)
    (hk : 1 ≤ k) (hl : ∀ S ∈ G, k ≤ S.card) :
    4*G.card ≤ capacity k (m/d) := by
  by_cases hg : G.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hg]
  obtain ⟨l,r,hg⟩ := h.grid hg
  let U := cells G c d
  have hsize := (h.bounds hb hg).2.2
  have hw : l+r ≤ m/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  let D (i : ℕ) := U.filter fun p => p.2-p.1=(i:ℤ)
  have hu : U.card ≤ ∑ i ∈ Icc (k-1) (m/d), (D i).card := by
    apply count_cover
    intro p hp
    obtain ⟨h1,h2⟩ := mem_box.mp (hg.cells hp)
    obtain ⟨S,hs,he⟩ := mem_image.mp hp
    have hi := (h.line hs).cell_width (h.star hs)
    rw [he] at hi
    have hh := hl S hs
    exact ⟨S.card-1,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hp,by omega⟩⟩
  have hcap (i : ℕ) (hi : i ∈ Icc (k-1) (m/d)) : (D i).card ≤ spanCount (m/d) i := by
    have inj (p : Pair) (hp : p ∈ D i) (q : Pair) (hq : q ∈ D i)
        (he : p.1=q.1) : p=q := by
      have h1 := (mem_filter.mp hp).2
      have h2 := (mem_filter.mp hq).2
      exact Prod.ext he (by omega)
    have h0 : (D i).card ≤ (Icc (-(i:ℤ)) 0).card := by
      apply count_inj Prod.fst _ inj
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have := mem_box.mp (hg.cells hp)
      exact mem_Icc.mpr (by omega)
    have h1 : (D i).card ≤ (Icc (-(l:ℤ)) ((r:ℤ)-i)).card := by
      apply count_inj Prod.fst _ inj
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have := mem_box.mp (hg.cells hp)
      exact mem_Icc.mpr (by omega)
    rw [Int.card_Icc] at h0 h1
    have := (mem_Icc.mp hi).2
    unfold spanCount
    omega
  unfold U at hu
  rw [h.count] at hu
  exact (Nat.mul_le_mul_left 4 (hu.trans (sum_le_sum hcap))).trans (interval_count hk _)


end WorstPoint


end
end Conjectures.Erdos272
