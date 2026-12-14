module

public import Conjectures.Erdos272.CoprimeWeighted

/-! A sharper reserve on grids carrying only progressions through the root. -/

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Rate23
open Finset
noncomputable section
open scoped Classical
open Plane

variable {n w d l r : ℕ} {U : Pool}

theorem maximum (h : Grid U l r) (hm : l+r ≤ 574) :
    23*U.card ≤ 20*(bills U l r).card+376 := by
  have h2 := root_lower checked hm
  have he : (sift (pairs (marks l r))).card = (prim l r).card := rfl
  rw [he,marks_card] at h2
  unfold rho at h2
  have hx : 23*(U.card:ℚ) ≤ 20*(bills U l r).card+376 := by
    have b := grid_bound h
    by_cases he : l = 0 ∨ r = 0
    · have ht := h.refill
      rw [card_box,show l*r = 0 by rcases he with rfl|rfl <;> simp] at ht
      have b' : 4*(U.card:ℚ) ≤ ((l:ℚ)+r)^2 + 4*((l:ℚ)+r) := by exact_mod_cast b
      have ht' : (U.card:ℚ)+(prim l r).card ≤ (l:ℚ)+r+1+(bills U l r).card := by
        simp only [zero_add] at ht
        exact_mod_cast ht
      push_cast at h2
      linarith only [b',ht',h2,sq_nonneg ((l:ℚ)+r-3),sq_nonneg ((l:ℚ)+r),
        show (0:ℚ) ≤ l from Nat.cast_nonneg _,show (0:ℚ) ≤ r from Nat.cast_nonneg _]
    obtain ⟨hp,hu⟩ := pure_two_sided h (by omega) (by omega)
    have hq : (U.card:ℚ)+(prim l r).card + 2 ≤ (l:ℚ)*r+(l+r)+(bills U l r).card := by
      exact_mod_cast hp
    have hv : (U.card:ℚ)+2 ≤ (l:ℚ)*r+(l+r) := by exact_mod_cast hu
    push_cast at h2
    linarith only [hq,hv,h2,sq_nonneg ((l:ℚ)-r),sq_nonneg ((l:ℚ)+r-115000/3293)]
  exact_mod_cast hx

theorem small_card (h : Grid U l r) :
    U.card ≤ (l+r+2)^2/4-3 := by
  have b : 2 ≤ l+r := grid_long h
  have a : U.card+2 ≤ (l+r)^2/4 + (l+r) := by
    by_cases he : l = 0 ∨ r = 0
    · have hs : U.card ≤ (Icc 2 (l+r)).card := by
        apply count_inj (fun p => (p.2-p.1).toNat)
        · intro p hp
          have := mem_box.mp (h.cells hp)
          have := h.long p hp
          rw [mem_Icc]
          omega
        · intro p hp q hq he'
          have := mem_box.mp (h.cells hp)
          have := h.long p hp
          have := mem_box.mp (h.cells hq)
          have := h.long q hq
          apply Prod.ext <;> omega
      rw [Nat.card_Icc] at hs
      have := Nat.pow_le_pow_left b 2
      omega
    have h1 := (pure_two_sided h (by omega) (by omega)).2
    have h2 := product_bound l r
    rw [sq]
    omega
  rw [show (l+r+2)^2 = (l+r)^2 + 4*(l+r) + 4 by ring]
  omega

def tariff (w : ℕ) := if w < 2 then 0 else min 376 (pureFee w + 2*((w+2)^2/4-3))
def charge (n d : ℕ) := tariff ((n-1)/d)
theorem pay (h : Grid U l r) (hn : n ≤ 574) (hd : 0 < d) (hw : (l+r)*d < n) :
    23*U.card ≤ 20*(bills U l r).card + charge n d := by
  have h1 := (Nat.le_div_iff_mul_le hd).mpr (show (l+r)*d ≤ n-1 by omega)
  have h2 := Nat.div_le_self (n-1) d
  have h3 := maximum h (by omega)
  have h4 := Nat.pow_le_pow_left (Nat.add_le_add_right h1 2) 2
  have h5 := small_card h
  have h6 := grid_long h
  have h7 := pure_volume h
  have h8 : pureFee (l+r) ≤ pureFee ((n-1)/d) := by unfold pureFee;split_ifs <;> omega
  unfold charge tariff
  split_ifs <;> omega

theorem cap (hn : 369 ≤ n) (hd : 0 < d) (ht : d ≤ 10) : 376 ≤ charge n d := by
  have hw : 24 ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hw 2) 2
  unfold charge tariff pureFee
  split_ifs <;> omega

end
end Conjectures.Erdos272.ReserveGrid.Rate23

