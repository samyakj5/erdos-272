module

public import Conjectures.Erdos272.BasinExcess

/-! Deduct the square of the exterior size from the shared exposure charge. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}

variable {L J : ℕ}

theorem levels (h : Atlas n A a) (L J : ℕ) :
    2*L*(∑ j ∈ range J, (Holes.allowed n A (L*(j+1))).card) + (exterior n A).card^2 ≤
      deficit n A + 2*L*J*(exterior n A).card := by
  let hits (x : ℤ) := ∑ j ∈ range J, if L*(j+1) ≤ (away n A x).card then 1 else (0:ℕ)
  have hi (x : ℤ) (_ : x ∈ region A) :
      L * hits x ≤ (degreeSet A x).card + (exterior n A).card := by
    apply le_trans _ (Holes.miss n A x)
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
    congrArg (fun i => i*(exterior n A).card) hc]


def allowance (N M L J Δ α β : ℕ) :=
  up (4*Δ*unit-α^2) (2*unit*L) + up ((M/J)*β) N

theorem amount (hb : Pine.Band n A α β) (h : Atlas n A a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hL : 0 < L) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (J : ℕ) :
    (∑ j ∈ range (n/J), (Holes.allowed n A (L*(j+1))).card)*unit ≤
      allowance N M L J Δ α β * n^2 := by
  have ho := Nat.mul_le_mul (show n/J ≤ M/J from Nat.div_le_div_right hM) hb.high
  have h₁ : 4*Δ*unit ≤ up (4*Δ*unit-α^2) (2*unit*L)*(2*unit*L) + α^2 :=
    Nat.sub_le_iff_le_add.mp (up_ge (Nat.mul_pos (Nat.mul_pos (by decide) unit_pos) hL))
  have h₂ := (up_ge (a:=(M/J)*β) (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn)
  have hw : n/J*((exterior n A).card*unit) ≤ up ((M/J)*β) N*n^2 := by
    nlinarith only [ho,Nat.mul_le_mul_right n h₂]
  apply mul_cancel (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) unit_pos) hL)
  unfold allowance
  nlinarith only [Nat.mul_le_mul_right (unit^2) (levels h L (n/J)),
    Nat.mul_le_mul_right unit hu,Nat.pow_le_pow_left hb.low 2,
    Nat.mul_le_mul_right (n^2) h₁,Nat.mul_le_mul_left (2*unit*L) hw]

end ShortBound.Basin

end
end Conjectures.Erdos272
