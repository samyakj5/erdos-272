module

public import Conjectures.Erdos272.PerStep

/-! Converting bounds on one step to bounds on all near-progression rows by exact subdivision. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound
open Holes CloseRows
variable {a : ℤ} {r Q Δ D : ℕ}

theorem stretch (W : ℕ → ℕ) (b : ℕ) (_hr : 0 < r) :
    ∑ j ∈ range (b*r), W (j/r) = (∑ i ∈ range b, W i)*r := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,add_mul]
    congr 1
    have he (j : ℕ) (hj : j ∈ range r) : W ((b*r+j)/r) = W b := by
      apply congrArg W
      apply Nat.div_eq_of_lt_le
      · omega
      rw [add_mul,one_mul]; exact Nat.add_lt_add_left (mem_range.mp hj) _
    rw [sum_congr rfl he,sum_const,card_range,smul_eq_mul,mul_comm]

/-- Give every step Q consecutive slots. Regroup the slots in bins of size n.
This lets the summation use a left endpoint even across a fractional step. -/
theorem rescale (W V : ℕ → ℕ) (hn : 0 < n) (hq : 0 < Q) (hd : D*Q ≤ r*n)
    (h : ∀ i d : ℕ, i*n ≤ Q*(d+1) → W d ≤ V i*n) :
    (∑ d ∈ range D, W d)*Q ≤ (∑ i ∈ range r, V i)*n^2 := by
  rw [← stretch W D hq,sq,← mul_assoc,← stretch V r hn,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset (f:=fun j => V (j/n)*n) (range_mono hd))
  apply sum_le_sum
  intro j _
  apply h
  have hh := Nat.div_mul_le_self j n
  have := Nat.mod_lt j hq
  have := Nat.div_add_mod j Q
  rw [mul_add,mul_one]
  omega

theorem Data.range_cover (h : Data n k A G a) (hk : 3*s+2 ≤ k) :
    (near G s).card ≤
      ∑ j ∈ range (n/(k-s-1)), (atStep G s (j+1)).card := by
  apply count_cover (fun j => atStep G s (j+1))
  intro S hs
  obtain ⟨hS,hf⟩ := mem_filter.mp hs
  have hc := h.big hS
  have hl := (core_longest (card_pos.mp (show 0 < S.card by omega))).ap.line
  have hsize : k-s-1 ≤ (core S).card-1 := by
    have := core_card S
    unfold f at hf
    omega
  have hu := (hl.bounds ((core_sub _).trans (h.inside (mem_union_left _ hS)))).2.2
  have hd := hl.pos
  have ha : step (core S) ≤ n/(k-s-1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ hsize).trans hu.le
  exact ⟨step (core S)-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hs,by omega⟩⟩

theorem Data.count (h : Data n k A G a) (hn : 5000 ≤ n) (hr : 0 < r)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*s+2 ≤ k) :
    (near G s).card*unit ≤ allowance k s Δ r * n^2 := by
  by_cases hs : s = 0
  · have he : near G s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hS,hs'⟩ := mem_filter.mp hS
      have := h.fringe (by omega) hS
      omega
    simp [he]
  have ha : 0 < k-s-1 := by omega
  let Q := quotient k s r
  have hq : 0 < Q := Nat.mul_pos hr ha
  have hd : n/(k-s-1)*Q ≤ r*n := by
    unfold Q quotient
    nlinarith only [Nat.mul_le_mul_left r (Nat.div_mul_le_self n (k-s-1))]
  have hw := rescale (fun j => (atStep G s (j+1)).card * unit)
    (rate k s Δ Q) (by omega) hq hd (fun i j hi =>
      per_step h.atlas hn hq hi hu (Nat.pos_of_ne_zero hs) (h.make hk (Nat.succ_pos j)))
  rw [← sum_mul,← running_eq (rate k s Δ Q)] at hw
  apply mul_cancel hq
  apply (Nat.mul_le_mul_right Q (Nat.mul_le_mul_right unit (h.range_cover hk))).trans
  apply hw.trans
  unfold allowance
  dsimp only
  rw [ite_eq_right hs]
  rw [mul_right_comm _ (n^2)]
  exact Nat.mul_le_mul_right _ (up_ge hq)

end ShortBound

end
end Conjectures.Erdos272
