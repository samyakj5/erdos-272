module

public import Conjectures.Erdos272.ReachSteps

/-! The exposure of a board position is shared among all core steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace ShortBound.Slope
open Holes CloseRows Reach
variable {n d s k v b E w₀ H M N i j Δ Q L J t r : ℕ}
variable {a x z : ℤ} {A F G : Family} {Z : Block}
set_option maxHeartbeats 3000000

theorem levels (h : Atlas n A a) (L J : ℕ) :
    2*L*(∑ j ∈ range J, (Holes.allowed n A (L*(j+1))).card) ≤
      deficit n A + 2*L*J*(exterior n A).card := by
  let hits (x : ℤ) := ∑ j ∈ range J, if L*(j+1) ≤ (away n A x).card then 1 else (0:ℕ)
  have hi (x : ℤ) (_ : x ∈ region A) :
      L * hits x ≤ (degreeSet A x).card + (exterior n A).card := by
    apply le_trans _ (miss n A x)
    by_cases hl : L = 0
    · simp [hl]
    have hh : (range J).filter (fun j => L*(j+1) ≤ (away n A x).card) ⊆
        range ((away n A x).card/L) := by
      intro j hj
      exact mem_range.mpr ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hl)).mpr
        (by simpa [mul_comm] using (mem_filter.mp hj).2))
    unfold hits
    rw [sum_boole, Nat.cast_id]
    exact (Nat.mul_le_mul_left L ((card_le_card hh).trans_eq (card_range _))).trans
      (Nat.mul_div_le _ _)
  have ho (x : ℤ) (_ : x ∈ exterior n A) : hits x ≤ J := by
    unfold hits
    rw [sum_boole, Nat.cast_id]
    exact (card_filter_le ..).trans_eq (card_range _)
  have h₁ := sum_le_sum hi
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at h₁
  have h₂ := sum_le_sum ho
  rw [sum_const,smul_eq_mul] at h₂
  have h₃ : (∑ j ∈ range J, (Holes.allowed n A (L*(j+1))).card) =
      ∑ x ∈ board n, hits x := by
    unfold hits
    rw [sum_comm (s:=board n)]
    simp [Holes.allowed]
  rw [h₃,← sum_sdiff h.sub]
  have hc := h.cut
  have he := h.space
  rw [show 2*n-(exterior n A).card = n + (region A).card by omega] at he
  rw [show board n \ region A = exterior n A from rfl]
  nlinarith only [h₁, Nat.mul_le_mul_left L h₂,degree_sum A,he,
    Nat.mul_le_mul_right (exterior n A).card h.size]

theorem outer (h : Atlas n A a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hΔ : Δ ≤ 110000) : (exterior n A).card * unit ≤ up (23*Δ) 10 * n := by
  let o := (exterior n A).card
  have ht : o ≤ n := by unfold o; have := h.cut; omega
  have he : o*(2*n-o)*unit ≤ 4*Δ*n^2 := (Nat.mul_le_mul_right unit
    ((Nat.le_add_left ..).trans h.space)).trans hu
  have h₁ : 50*o ≤ 13*n := by
    by_contra! hgt
    have hq := Nat.mul_pos (show 0 < 50*o-13*n by omega) (show 0 < 87*n-50*o by omega)
    zify [show o ≤ 2*n by omega,ht] at he
    unfold unit at he
    zify [hgt.le,show 50*o ≤ 87*n by omega] at hq
    zify at hΔ
    norm_num at he
    nlinarith only [he,hq,mul_le_mul_of_nonneg_right hΔ (sq_nonneg (n:ℤ))]
  by_cases hz : n = 0
  · simp [hz] at ht
    change o * unit ≤ _
    simp [ht]
  apply mul_cancel (Nat.pos_of_ne_zero hz)
  change o*unit*n ≤ _
  have h₂ := up_ge (a:=23*Δ) (by decide : 0 < 10)
  have h₃ : 40*n ≤ 23*(2*n-o) := by omega
  nlinarith only [Nat.mul_le_mul_left (o*unit) h₃,he,Nat.mul_le_mul_right (n^2) h₂]


def allowance (N M L J Δ : ℕ) :=
  up (2*Δ) L + up ((M/J)*up (23*Δ) 10) N

theorem amount (h : Atlas n A a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hΔ : Δ ≤ 110000) (hL : 0 < L)
    (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (J : ℕ) :
    (∑ j ∈ range (n/J), (Holes.allowed n A (L*(j+1))).card)*unit ≤
      allowance N M L J Δ * n^2 := by
  have ho := Nat.mul_le_mul (show n/J ≤ M/J from Nat.div_le_div_right hM) (outer h hu hΔ)
  have h₁ := up_ge (a:=2*Δ) hL
  have h₂ := (up_ge (a:=(M/J)*up (23*Δ) 10) (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn)
  have hw : n/J*((exterior n A).card*unit) ≤ up ((M/J)*up (23*Δ) 10) N*n^2 := by
    nlinarith only [ho,Nat.mul_le_mul_right n h₂]
  apply mul_cancel hL
  unfold allowance
  nlinarith only [Nat.mul_le_mul_right unit (levels h L (n/J)),hu,
    Nat.mul_le_mul_right (n^2) h₁,Nat.mul_le_mul_left L hw]

end ShortBound.Slope
end
end Conjectures.Erdos272

