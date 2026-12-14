module

public import Conjectures.Erdos272.PineSecond

/-! Numerical charges with conditional exposure and first-stripe deductions. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace ShortBound.Pine
open Holes CloseRows Reach
open Hit (Base laterG)
variable {n k s t d H N M Q L Δ lo hi : ℕ} {F G A : Family} {a : ℤ}
def allowance (N M L J Δ hi : ℕ) :=
  up (2*Δ) L + up ((M/J)*hi) N

theorem amount (hb : Band n A lo hi) (h : Atlas n A a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hL : 0 < L)
    (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (J : ℕ) :
    (∑ j ∈ range (n/J), (Holes.allowed n A (L*(j+1))).card)*unit ≤
      allowance N M L J Δ hi * n^2 := by
  have ho := Nat.mul_le_mul (show n/J ≤ M/J from Nat.div_le_div_right hM) hb.high
  have h₁ := up_ge (a:=2*Δ) hL
  have h₂ := (up_ge (a:=(M/J)*hi) (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn)
  have hw : n/J*((exterior n A).card*unit) ≤ up ((M/J)*hi) N*n^2 := by
    nlinarith only [ho,Nat.mul_le_mul_right n h₂]
  apply mul_cancel hL
  unfold allowance
  nlinarith only [Nat.mul_le_mul_right unit (Slope.levels h L (n/J)),hu,
    Nat.mul_le_mul_right (n^2) h₁,Nat.mul_le_mul_left L hw]



def per (N k H s Δ Q i lo hi : ℕ) : ℕ :=
  let a := k-2*s-1
  let E := chargeAt k s Δ Q i lo hi 0
  let v := (Q-s*i)/(i*a)
  let r := Maple.residual k s E 0 (laterG N k s H i (max v 1))
  if i = 0 ∨ 14 < v then r else min r (Pine.across N i s
    (if 1 < v then chargeAt k s Δ Q i lo hi 1 else 0) (laterG N k s H i v) v
    (running (width k s Δ Q i lo hi) v)
    (running (fun j => width k s Δ Q i lo hi (j+1)) (v-1))
    (running (fun j => width k s Δ Q i lo hi (j+2)) (v-2)))

theorem per_step (hb : Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hN : 150 ≤ N) (hn : N ≤ n) (hq : 0 < Q) (hi' : d*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) (atStep G s d)) :
    (atStep G s d).card*unit ≤ (Holes.allowed n A ((k-2*s-3)*d)).card*unit +
      per N k H s Δ Q d lo hi*n := by
  have h := l.atlas
  have hsub : atStep G s d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have he := exposed h hb (hN.trans hn) hq hi' hu k s 0
  rw [show Reach.extent k s 0 = k-2*s-3 by simp [Reach.extent]] at he
  have hp := hg.step_pos
  have hf := Maple.first_residual hg hs he
    (Nat.le_add_right _ (0*n)) (hg.fan_rate hi' hp) hN hn hH (hD.sub hsub)
  unfold per
  dsimp only
  by_cases hy : d = 0 ∨ 14 < (Q-s*d)/(d*(k-2*s-1))
  · rw [ite_eq_left hy]
    exact hf
  · rw [ite_eq_right hy,min_mul_of_nonneg _ _ (Nat.zero_le _)]
    have hu' := bound_second hg (hD.sub hsub) hN hn (hg.fan_rate hi' hp)
      (Pine.labels_stripe hb hs l hg hsub (hN.trans hn) hq hi' hp hu (hg.fan_rate hi' hp))
      (firstWidth hb hs l hg hsub (hN.trans hn) hq hi' hp hu (hg.fan_rate hi' hp))
      (column_cap hb hs l hg hsub (hN.trans hn) hq hi' hp hu (hg.fan_rate hi' hp))
    exact (le_min hf hu').trans (by rw [min_add_add_left]; exact le_rfl)

def exactCost (N M k H s Δ lo hi : ℕ) : ℕ :=
  if 0 < s ∧ 2*s+4 ≤ k then
    allowance N M (k-2*s-3) (k-s-1) Δ hi +
      up (running (fun j => per N k H s Δ M (j+1) lo hi) (M/(k-s-1))) N
  else Reach.exactCost N M k s Δ

theorem direct (hb : Band n A lo hi) (h : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*s+2 ≤ k) :
    (near G s).card*unit ≤ exactCost N M k H s Δ lo hi * n^2 := by
  unfold exactCost
  split
  case isFalse => exact Reach.direct h hN hn hM hu hk
  next h₀ =>
    obtain ⟨hs,hg⟩ := h₀
    let f := fun j => per N k H s Δ M (j+1) lo hi
    have hh (j : ℕ) :
        (atStep G s (j+1)).card*unit ≤
          (Holes.allowed n A ((k-2*s-3)*(j+1))).card*unit + f j*n :=
      per_step hb h hH hD hN hn (by omega : 0 < M)
        (show (j+1)*n ≤ M*(j+1) from (Nat.mul_le_mul_left _ hM).trans_eq (mul_comm ..))
        hu hs (h.make hk (Nat.succ_pos j))
    apply (Nat.mul_le_mul_right unit (h.range_cover hk)).trans
    rw [sum_mul]
    apply (sum_le_sum (fun j _ => hh j)).trans
    rw [sum_add_distrib,← sum_mul,← sum_mul,add_mul]
    apply Nat.add_le_add (amount hb h.atlas hu (by omega) hN hn hM _)
    rw [sq,← mul_assoc]
    apply Nat.mul_le_mul_right
    have hz : (∑ j ∈ range (n/(k-s-1)), f j) ≤ running f (M/(k-s-1)) := by
      rw [running_eq]
      exact sum_le_sum_of_subset (range_mono (Nat.div_le_div_right hM))
    exact hz.trans ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn))

def cost (N M k H t Δ lo hi : ℕ) := running (fun s => exactCost N M k H s Δ lo hi) t
end ShortBound.Pine
end
end Conjectures.Erdos272
