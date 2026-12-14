module

public import Conjectures.Erdos272.Rate23Pure

/-! Paying for every active step from the distribution of available grid lengths. -/

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Rate23
open Finset
noncomputable section
open scoped Classical

variable {n w d : ℕ}

def bit (w k : ℕ) := if k ≤ w then 1 else 0
def formula (w : ℕ) : ℕ :=
  3*bit w 2 +
  6*bit w 3 +
  29*bit w 4 +
  6*bit w 5 +
  8*bit w 6 +
  8*bit w 7 +
  26*bit w 8 +
  10*bit w 9 +
  12*bit w 10 +
  12*bit w 11 +
  38*bit w 12 +
  14*bit w 13 +
  16*bit w 14 +
  16*bit w 15 +
  18*bit w 16 +
  18*bit w 17 +
  20*bit w 18 +
  20*bit w 19 +
  22*bit w 20 +
  22*bit w 21 +
  24*bit w 22 +
  24*bit w 23 +
  4*bit w 24

set_option maxHeartbeats 4000000 in
theorem vector (w : ℕ) : tariff w ≤ formula w := by
  by_cases hw : w < 24
  · have hx : ∀ v ∈ range 24, tariff v ≤ formula v := by decide +kernel
    exact hx w (mem_range.mpr hw)
  have he (k : ℕ) (hk : k ≤ 24) : bit w k = 1 := ite_eq_left (by omega)
  unfold formula
  rw [he 2 (by decide),he 3 (by decide),he 4 (by decide),he 5 (by decide),he 6 (by decide),he 7 (by decide),he 8 (by decide),he 9 (by decide),he 10 (by decide),he 11 (by decide),he 12 (by decide),he 13 (by decide),he 14 (by decide),he 15 (by decide),he 16 (by decide),he 17 (by decide),he 18 (by decide),he 19 (by decide),he 20 (by decide),he 21 (by decide),he 22 (by decide),he 23 (by decide),he 24 (by decide)]
  unfold tariff
  rw [ite_eq_right (by omega : ¬ w < 2)]
  exact min_le_left ..

theorem columns (hn : 1 ≤ n) (hd : d ∈ Icc 1 n) (k : ℕ) :
    bit ((n-1)/d) k = room n k d := by
  unfold bit room
  simp only [Nat.le_div_iff_mul_le (mem_Icc.mp hd).1]
  split_ifs <;> omega

set_option maxHeartbeats 8000000 in
theorem total (hn : 1 ≤ n) : (∑ d ∈ Icc 1 n, charge n d) ≤ 37*n := by
  apply (sum_le_sum (s:=Icc 1 n) (fun d _ => vector ((n-1)/d))).trans
  have hh (k : ℕ) (hk : 0 < k) :
      k * (∑ d ∈ Icc 1 n, bit ((n-1)/d) k) ≤ n-1 := by
    rw [sum_congr rfl (fun d hd => columns hn hd k)]
    exact room_total n hk
  unfold formula
  simp only [sum_add_distrib, ← mul_sum]
  have h2 := hh 2 (by decide)
  have h3 := hh 3 (by decide)
  have h4 := hh 4 (by decide)
  have h5 := hh 5 (by decide)
  have h6 := hh 6 (by decide)
  have h7 := hh 7 (by decide)
  have h8 := hh 8 (by decide)
  have h9 := hh 9 (by decide)
  have h10 := hh 10 (by decide)
  have h11 := hh 11 (by decide)
  have h12 := hh 12 (by decide)
  have h13 := hh 13 (by decide)
  have h14 := hh 14 (by decide)
  have h15 := hh 15 (by decide)
  have h16 := hh 16 (by decide)
  have h17 := hh 17 (by decide)
  have h18 := hh 18 (by decide)
  have h19 := hh 19 (by decide)
  have h20 := hh 20 (by decide)
  have h21 := hh 21 (by decide)
  have h22 := hh 22 (by decide)
  have h23 := hh 23 (by decide)
  have h24 := hh 24 (by decide)
  linarith only [show (n-1:ℕ) ≤ n from Nat.sub_le ..,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24, Nat.zero_le n]

end
end Conjectures.Erdos272.ReserveGrid.Rate23

