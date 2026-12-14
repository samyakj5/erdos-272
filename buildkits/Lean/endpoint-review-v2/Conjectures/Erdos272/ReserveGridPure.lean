module

public import Conjectures.Erdos272.ReserveGridPureBound

/-! The full cost of rooted grids is at most 131/240 per board position. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid
open scoped Classical

variable {n d k l r w : ℕ} {U : Pool}


def room (n k d : ℕ) := if k*d < n then 1 else 0

def pureRate (n d : ℕ) : ℕ :=
  room n 2 d + 2*room n 3 d + 23*room n 4 d + 16*room n 8 d + 24*room n 12 d

theorem room_total (n : ℕ) (hk : 0 < k) :
    k*(∑ d ∈ Icc 1 n, room n k d) ≤ n-1 := by
  unfold room
  rw [sum_boole,Nat.cast_id]
  have hs : (Icc 1 n).filter (fun d => k*d < n) ⊆ Icc 1 ((n-1)/k) := by
    intro d hd
    obtain ⟨hd,hx⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(Nat.le_div_iff_mul_le hk).mpr
      (by rw [Nat.mul_comm]; omega)⟩
  have hc := card_le_card hs
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hc
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hk).mp hc

theorem pure_rate_total (n : ℕ) :
    12*(∑ d ∈ Icc 1 n, pureRate n d) ≤ 131*(n-1) := by
  unfold pureRate
  simp only [sum_add_distrib,← mul_sum]
  have := room_total n (by decide : 0 < 2)
  have := room_total n (by decide : 0 < 3)
  have := room_total n (by decide : 0 < 4)
  have := room_total n (by decide : 0 < 8)
  have := room_total n (by decide : 0 < 12)
  omega

theorem pure_rate (n d : ℕ) : RootedEstimate n d (pureRate n d) := by
  intro U l r h hn
  apply (pure_volume h).trans
  apply Nat.add_le_add_left
  have hr : ∀ k ≤ l+r, room n k d = 1 := fun k hk =>
    ite_eq_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) hn)
  have h2 := hr 2 (grid_long h)
  have h3 := hr 3
  have h4 := hr 4
  have h8 := hr 8
  have h12 := hr 12
  unfold pureFee pureRate
  split_ifs
  · omega
  · have := h3 (by omega)
    omega
  · have := h3 (by omega)
    have := h4 (by omega)
    omega
  · have := h3 (by omega)
    have := h4 (by omega)
    have := h8 (by omega)
    omega
  · have := h3 (by omega)
    have := h4 (by omega)
    have := h8 (by omega)
    have := h12 (by omega)
    omega

theorem exists_pure_tight {n : ℕ} :
    ∃ u : ℕ → ℕ, (∀ d ∈ Icc 1 n, RootedEstimate n d (u d)) ∧
      (∑ d ∈ Icc 1 n, u d) ≤ 11*n :=
  ⟨pureRate n,fun d _ => pure_rate n d,by have := pure_rate_total n; omega⟩

theorem exists_pure {n : ℕ} (_hn : 5000 ≤ n) :
    ∃ u : ℕ → ℕ, (∀ d ∈ Icc 1 n, RootedEstimate n d (u d)) ∧
      (∑ d ∈ Icc 1 n, u d) ≤ 20*n := by
  obtain ⟨u,hu,hs⟩ := exists_pure_tight (n := n)
  exact ⟨u,hu,by omega⟩

end ReserveGrid

end
end Conjectures.Erdos272
