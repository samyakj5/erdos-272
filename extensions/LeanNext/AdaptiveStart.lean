module

public import LeanNext.UnequalOpenings

/-! paper/tex/pairs.tex, eq:pairs-two of Proposition prop:pairs-long,
the first case of Lemma lem:pairs-graph. We count ordinary avoiding
intervals and their two boundary lists together. A prescribed upper
bound for the latest start or an affine bound relative to the left
extent gives simultaneous estimates for both counts. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.AdaptiveStart
open Finset WorstPoint UnequalOpenings
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B H K : Block} {n p b : ℕ} {c : ℤ}

/-- Allow starts up to a and allow the centre to move left as far as
position l+1. The right endpoint of every interval is still at most n. -/
theorem early_at {a l : ℕ} (w : Witness F n c B)
    (f : UnequalOpenings.Frame F n c H K p b)
    (hp : p ≤ a) (hl : l ≤ (c-1).toNat) (ha : a+B.card+l ≤ n) :
    2*(avoids (ordinary F) c).card + 2*a*(B.card+l) + a*a ≤ a*(2*n+1) ∧
      p+b-1 ≤ n-1-B.card-l+a := by
  let R := n-1-l-a
  have hc := mem_board.mp w.point
  have room := f.room w
  have two := w.two
  have count : 2*(avoids (ordinary F) c).card + 2*a*B.card ≤ a*(2*R+a+3) := by
    refine UnequalGap.near_count (fun S => lo S-c) (fun S => hi S-c) ?_ ?_
      (by unfold R; omega)
    · intro S hs
      have line := ordinary_line hs
      have sub := ordinary_sub _ _ hs
      have low := w.lower S (mem_avoids.mpr ⟨sub,(mem_avoids.mp hs).2⟩)
      have sides := f.bounds _ hs
      have top := (mem_board.mp (w.inside sub (hi_mem line.ne))).2
      have width := line.width
      rw [Nat.cast_one,mul_one] at width
      unfold R
      omega
    intro S hs T ht eq₁ eq₂
    exact (ordinary_line hs).ext (ordinary_line ht) (by omega) (by omega)
  refine ⟨?_,by omega⟩
  rw [show 2*n+1 = (2*R+a+3) + (2*l+a) by unfold R; omega]
  nlinarith only [count]

theorem early {a : ℕ} (w : Witness F n c B)
    (f : UnequalOpenings.Frame F n c H K p b)
    (hp : p ≤ a) (ha : a+B.card ≤ n) :
    2*(avoids (ordinary F) c).card + 2*a*B.card + a*a ≤ a*(2*n+1) ∧
      p+b-1 ≤ n-1-B.card+a := by
  simpa only [Nat.add_zero,Nat.sub_zero] using
    early_at (l := 0) w f hp (Nat.zero_le _) (by omega)

/-- Put t = k(2(n−h)+1)−2g. On the diagonal p+g ≤ kL, the
interval estimate becomes 2ko ≤ p(t−(k+2)p). Complete the square
at the rational vertex, avoiding a division or rounding hypothesis. -/
private theorem area {o h L k g : ℕ} (hh : h ≤ n)
    (count : 2*o + 2*p*(h+L) + p*p ≤ p*(2*n+1)) (hg : p+g ≤ k*L) :
    8*k*(k+2)*o ≤ (k*(2*(n-h)+1)-2*g)^2 := by
  let t := k*(2*(n-h)+1)-2*g
  have trim : k*(2*(n-h)+1) ≤ t+2*g := by unfold t; omega
  have room : 2*o + 2*p*L + p*p ≤ p*(2*(n-h)+1) := by
    rw [show 2*n+1 = 2*(n-h)+1+2*h by omega] at count
    nlinarith only [count]
  have curve : 2*k*o + (k+2)*p*p ≤ p*t := by
    have scale := Nat.mul_le_mul_left k room
    have cut := Nat.mul_le_mul_left (2*p) hg
    have top := Nat.mul_le_mul_left p trim
    nlinarith only [scale,cut,top]
  have square := UnequalGap.basic_square (2*(k+2)*p) t
  have scaled := Nat.mul_le_mul_left (4*(k+2)) curve
  change 8*k*(k+2)*o ≤ t^2
  nlinarith only [scaled,square]

/-- For the boundary correction combine twice the slope inequality
with k−1 copies of p+L ≤ n−h. -/
private theorem boundary {D L k g s : ℕ} (hk : 0 < k)
    (start : p+L ≤ D+1) (ends : s+L ≤ p+D) (hg : p+g ≤ k*L) :
    (k+1)*s + 2*g ≤ 2*k*D+k-1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  have h : (1+j+1)*s + 2*g + 1 ≤ 2*(1+j)*D+(1+j) := by
    have a := Nat.mul_le_mul_left j start
    have b := Nat.mul_le_mul_left (1+j+1) ends
    nlinarith only [a,b,hg]
  omega

theorem diagonal {k g : ℕ} (w : Witness F n c B)
    (f : UnequalOpenings.Frame F n c H K p b)
    (hk : 0 < k) (hg : p+g ≤ k*((c-1).toNat)) :
    8*k*(k+2)*(avoids (ordinary F) c).card ≤ (k*(2*(n-B.card)+1)-2*g)^2 ∧
      (k+1)*(p+b-1)+2*g ≤ 2*k*(n-1-B.card)+k-1 := by
  have hc := mem_board.mp w.point
  have room := f.room w
  have count := (early_at (l := (c-1).toNat) w f (le_refl p) le_rfl (by omega)).1
  exact ⟨area (by omega) count hg,boundary hk (by omega) (by omega) hg⟩

/-- A second boundary estimate, convenient when the denominator k
is already used in the comparison. -/
theorem diagonal_simple {k g : ℕ} (w : Witness F n c B)
    (f : UnequalOpenings.Frame F n c H K p b)
    (hk : 0 < k) (hg : p+g ≤ k*((c-1).toNat)) :
    8*k*(k+2)*(avoids (ordinary F) c).card ≤ (k*(2*(n-B.card)+1)-2*g)^2 ∧
      k*(p+b-1)+g ≤ (2*k-1)*(n-1-B.card) := by
  refine ⟨(diagonal w f hk hg).1,?_⟩
  have room := f.room w
  have pos : 0 < (c-1).toNat := by
    by_contra! low
    rw [show (c-1).toNat = 0 by omega,Nat.mul_zero] at hg
    omega
  have start : p ≤ n-1-B.card := by omega
  have ends : p+b-1+(c-1).toNat ≤ p+(n-1-B.card) := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  rw [show 2*(1+j)-1 = 1+2*j by omega]
  have a := Nat.mul_le_mul_left j start
  have b := Nat.mul_le_mul_left (1+j) ends
  nlinarith only [a,b,hg]

end
end Conjectures.Erdos272.Middle.AdaptiveStart
