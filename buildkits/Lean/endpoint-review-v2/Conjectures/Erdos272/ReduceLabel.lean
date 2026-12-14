module

public import Conjectures.Erdos272.ReducePrecise

/-! A directly checked quadratic estimate in each step range. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Finer
open Holes
variable {a : ℤ} {Q i Δ L z₀ D : ℕ}

def iterateRoot (u : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j+1, x => iterateRoot u j ((x+u/x)/2)

def alternate (Δ z : ℕ) : ℕ :=
  if 4*Δ*unit+z*z < 2*z*unit then
    if 2*Δ*unit < z*z then
      let u := z*z-2*Δ*unit
      let r := iterateRoot u 5 z
      let E := z-u/(r+1)
      if 4*Δ*unit+2*E*E ≤ 4*z*E then E else z+500+up (Δ*unit) z
    else z+500+up (Δ*unit) z
  else unit

def label (Δ z : ℕ) := min (labelRate Δ z) (alternate Δ z)

theorem alt_bound (h : Atlas n A a) (hn : 2000 ≤ n) (hz : z₀*n ≤ unit*L)
    (hl : 2*L ≤ n) (hu : deficit n A*unit ≤ 4*Δ*n^2) :
    (Holes.allowed n A L).card*unit ≤ alternate Δ z₀*n := by
  unfold alternate
  split
  next hp =>
    obtain ⟨y,hy,hy₁,hy₂⟩ := between hn hz
    have hpos : 0 < z₀ := by
      by_contra! h0
      rw [show z₀ = 0 by omega] at hp
      simp at hp
    have h₀ : 2*y ≤ n := by omega
    have hc := precise_threshold (by omega) hu hy₁ h₀ (by simpa only [sq] using hp)
    have he := h.edges h₀ hc
    have h₁ := coarse (by omega) hu hy₁ hy₂ hpos he.1
    have hs : Holes.allowed n A L ⊆ Holes.allowed n A y := by
      intro x hx
      obtain ⟨h₂,h₃⟩ := mem_allowed.mp hx
      exact mem_allowed.mpr ⟨h₂,hy.trans h₃⟩
    apply (Nat.mul_le_mul_right _ (card_le_card hs)).trans
    split
    next ht =>
      have hd : deficit n A < 2*y^2 := by
        apply Nat.lt_of_mul_lt_mul_right (a:=unit^2)
        nlinarith only [Nat.mul_le_mul_right unit hu,Nat.pow_le_pow_left hy₁ 2,
          Nat.mul_lt_mul_of_pos_right ht (show 0 < n^2 from Nat.pow_pos (by omega))]
      dsimp only
      split
      next he' =>
        exact sharp hu hy₁ (he.2 hd).1 (he.2 hd).2 (by simpa only [sq,mul_assoc] using he')
      exact h₁
    exact h₁
  rw [mul_comm unit n]
  exact Nat.mul_le_mul_right unit ((card_le_card (filter_subset ..)).trans_eq (card_board n))

theorem labels (h : Atlas n A a) (hn : 2000 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    (Holes.allowed n A ((k-2*s-3)*d)).card*unit ≤ label Δ (spanRate k s Q i)*n := by
  unfold label
  rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
  refine le_min (Mid.labels h hn hq hi hu) ?_
  let L := min ((k-2*s-3)*d) (n/2)
  have hh : 2*L ≤ n := by have : L ≤ n/2 := min_le_right ..; omega
  have hz := Mid.span_lower (k:=k) (s:=s) hn hq hi
  have hs : Holes.allowed n A ((k-2*s-3)*d) ⊆ Holes.allowed n A L := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_allowed.mp hx
    exact mem_allowed.mpr ⟨hx,(min_le_left ..).trans hy⟩
  exact (Nat.mul_le_mul_right unit (card_le_card hs)).trans (alt_bound h hn hz hh hu)

end ShortBound.Finer

end
end Conjectures.Erdos272
