module

public import Conjectures.Erdos272.DescentHitProbe

/-! Weighted near-row count with only the active witness columns. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

set_option maxHeartbeats 600000
namespace ShortBound.Hit
open Holes CloseRows Reach Slope
variable {a : ℤ} {Q i Δ L r N v E w₀ H : ℕ} {Z : Block}

def stepSlope (N k H s Δ Q i : ℕ) : ℕ :=
  let a := k-2*s-1
  let E := Reach.label Δ (spanRate k s Q i)
  let g := firstG N k s H
  let v := (Q-s*i)/(i*a)
  let w := E*Q/(i*unit)+2
  let r := residual s E g
  if i = 0 ∨ 14 < v then r else min r (acrossSlope N s E (laterG N k s H i v) v w
    (running (wAt k s Δ Q i) v) (running (fun j => labelAt k s Δ Q i (j+1)) (v-1)))


private theorem absorb {a b c d e f g h j x : ℕ}
    (h₁ : a ≤ b) (h₂ : c ≤ x + d) (h₃ : e ≤ f) (h₄ : g ≤ h) :
    max a (min (x+j) c + e) + g ≤ x+(max b (min j d + f) + h) := by
  rw [← add_assoc]
  apply Nat.add_le_add _ h₄
  apply max_le
  · exact h₁.trans ((le_max_left ..).trans (Nat.le_add_left ..))
  apply le_trans _ (Nat.add_le_add_left (le_max_right ..) _)
  rw [← add_assoc]
  apply Nat.add_le_add _ h₃
  rcases le_total j d with hj | hd
  · rw [min_eq_left hj]
    exact min_le_left ..
  rw [min_eq_right hd]
  exact (min_le_right ..).trans h₂

theorem bound_second {b P : ℕ} (h : Batch n k s d Z F) (hD : Base F H) (hN : 150 ≤ N)
    (hn : N ≤ n) (he : Z.card*unit ≤ E*n)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ w₀)
    (hs : ∀ x y, (touch (column F d x) (Z ∩ stripe n d y)).card ≤ b)
    (hm : ∀ x, (column F d x).card*unit ≤ Z.card*unit + P*n) :
    F.card*unit ≤ Z.card*unit + acrossSlope N s E (laterG N k s H d v) v w₀ b P*n := by
  have ha : 0 < length k s := by unfold length; have := h.long; omega
  let w := min (min (n/length k s) (2*H)) (min d H*v)
  have hf (z : ℤ) : (fans F z).card ≤ w := le_min
    (le_min (batch_g h z) (witness_fan h hD z)) (column_fan h hD hv z)
  have hg := norm_later ha hN hn H d v
  have ht := h.fan_shift hf hv hs hm hw
  have hh {a : ℕ} : a ≤ up a N*n :=
    (up_ge (by omega)).trans (Nat.mul_le_mul_left _ hn)
  unfold acrossSlope
  apply ht.trans
  have hu : (2*Z.card+(w₀+s)*v)*unit ≤ Z.card*unit + (E+up ((w₀+s)*v*unit) N)*n := by
    nlinarith only [he,hh (a:=(w₀+s)*v*unit)]
  have hg' : s*w*unit ≤ s*laterG N k s H d v*n := (mul_assoc ..).le.trans ((Nat.mul_le_mul_left s hg).trans (mul_assoc ..).symm.le)
  have h₁ := hh (a:=(2*s+1)*(b+s*v)*unit)
  have h₂ := hh (a:=(2*s-1)*b*unit)
  rw [add_mul _ _ n,max_mul_of_nonneg _ _ (Nat.zero_le _),add_mul _ _ n,
    min_mul_of_nonneg _ _ (Nat.zero_le _)]
  exact absorb h₁ hu h₂ hg'

theorem per_step (l : Data n k A G a) (hH : 0 < H) (hD : Base G H) (hN : 150 ≤ N) (hn : N ≤ n) (hq : 0 < Q) (hi : d*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hk : 4*s+2 ≤ k) (hg : Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) (atStep G s d)) :
    (atStep G s d).card*unit ≤ (Holes.allowed n A ((k-2*s-3)*d)).card*unit + stepSlope N k H s Δ Q d*n := by
  have h := l.atlas
  have hsub : atStep G s d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have he := Reach.labels (k:=k) (s:=s) h (hN.trans hn) hq hi hu
  have hf := first_residual hg hs he hk hN hn hH (hD.sub hsub)
  unfold stepSlope
  dsimp only
  split
  · exact hf
  next hi' =>
    have hp := Nat.pos_of_ne_zero (fun he => hi' (.inl he))
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    have hu' := bound_second hg (hD.sub hsub) hN hn he (hg.fan_rate hi hp)
      (fun x => w_rate h hi hp hg.step_pos he x (by omega))
      (labels_stripe hs l hg hsub (hN.trans hn) hq hi hp hu (hg.fan_rate hi hp))
      (tail_all hs l hg hsub (hN.trans hn) hq hi hu (hg.fan_rate hi hp))
    exact (le_min hf hu').trans (by rw [min_add_add_left]; exact le_rfl)


def exactCost (N M k H s Δ : ℕ) : ℕ :=
  if 0 < s ∧ 4*s+2 ≤ k ∧ Δ ≤ 110000 then
    Slope.allowance N M (k-2*s-3) (k-s-1) Δ +
      up (running (fun j => stepSlope N k H s Δ M (j+1)) (M/(k-s-1))) N
  else Reach.exactCost N M k s Δ

variable {M : ℕ}

theorem direct (h : Data n k A G a) (hH : 0 < H) (hD : Base G H) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*s+2 ≤ k) :
    (near G s).card*unit ≤ exactCost N M k H s Δ * n^2 := by
  unfold exactCost
  split
  case isFalse => exact Reach.direct h hN hn hM hu hk
  rename_i h₀
  obtain ⟨hs,hk',hΔ⟩ := h₀
  let f := fun j => stepSlope N k H s Δ M (j+1)
  have hh (j : ℕ) :
      (atStep G s (j+1)).card*unit ≤
        (Holes.allowed n A ((k-2*s-3)*(j+1))).card*unit + f j * n :=
    per_step h hH hD hN hn (by omega : 0 < M)
      (show (j+1)*n ≤ M*(j+1) from (Nat.mul_le_mul_left _ hM).trans_eq (mul_comm ..))
      hu hs hk' (h.make hk (Nat.succ_pos j))
  apply (Nat.mul_le_mul_right unit (h.range_cover hk)).trans
  rw [sum_mul]
  apply (sum_le_sum (fun j _ => hh j)).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,add_mul]
  apply Nat.add_le_add (Slope.amount h.atlas hu hΔ (by omega) hN hn hM _)
  rw [sq,← mul_assoc]
  apply Nat.mul_le_mul_right
  have hz : (∑ j ∈ range (n/(k-s-1)), f j) ≤ running f (M/(k-s-1)) := by
    rw [running_eq]
    exact sum_le_sum_of_subset (range_mono (Nat.div_le_div_right hM))
  exact hz.trans ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn))

def cost (N M k H t Δ : ℕ) := running (fun s => exactCost N M k H s Δ) t

end ShortBound.Hit

end
end Conjectures.Erdos272
