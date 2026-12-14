module

public import Conjectures.Erdos272.SlopeProbe

/-! Use a single exposure allowance for the first label in all steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

set_option maxHeartbeats 600000
namespace CloseRows

variable {Z : Block} {v g : ℕ}

theorem Batch.fan_shift {M : ℕ} (h : Batch n k s d Z G)
    (hg : ∀ z, (fans G z).card ≤ g)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x y, (touch (column G d x) (Z ∩ stripe n d y)).card ≤ b)
    (he : ∀ x, (column G d x).card*ShortBound.unit ≤ Z.card*ShortBound.unit+M*n)
    (hm : ∀ x, (Z ∩ stripe n d x).card ≤ m) :
    G.card*ShortBound.unit ≤ max ((2*s+1)*(b+s*v)*ShortBound.unit)
      (min (Z.card*ShortBound.unit+M*n) ((2*Z.card+(m+s)*v)*ShortBound.unit) + (2*s-1)*b*ShortBound.unit) +
        s*g*ShortBound.unit := by
  by_cases hh : ∀ x, (column G d x).card ≤ b+s*v
  · have hh' := Nat.mul_le_mul_right ShortBound.unit (h.small_columns hg hh)
    rw [add_mul] at hh'
    exact hh'.trans (Nat.add_le_add_right (le_max_left ..) _)
  push Not at hh
  obtain ⟨x,hx⟩ := hh
  have hr := Nat.mul_le_mul_right ShortBound.unit (h.fan_remainder hg hv hw hx)
  have ht := he x
  have hu := Nat.mul_le_mul_right ShortBound.unit (h.column_cap hv hm x)
  have ha := congrArg (fun a => a*ShortBound.unit) (card_sdiff_add_card_eq_card (column_sub G d x))
  rw [add_mul] at ha hr
  rw [← ha,add_comm]
  apply le_trans (Nat.add_le_add (le_min ht hu) hr)
  rw [← add_assoc]
  exact Nat.add_le_add_right (le_max_right ..) _

end CloseRows

namespace ShortBound.Slope
open Holes CloseRows Reach
variable {a : ℤ} {Q i Δ L r N v E w₀ : ℕ} {Z : Block}

def acrossSlope (N s E g v w b M : ℕ) : ℕ :=
  max (up ((2*s+1)*(b+s*v)*unit) N)
    (min M (E+up ((w+s)*v*unit) N) + up ((2*s-1)*b*unit) N) + s*g

def stepSlope (N k s Δ Q i : ℕ) : ℕ :=
  let a := k-2*s-1
  let E := Reach.label Δ (spanRate k s Q i)
  let g := up unit a
  let v := (Q-s*i)/(i*a)
  let w := E*Q/(i*unit)+2
  let r := residual s E g
  if i = 0 ∨ 14 < v then r else min r (acrossSlope N s E g v w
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

theorem bound_second {b H : ℕ} (h : Batch n k s d Z F) (hN : 150 ≤ N)
    (hn : N ≤ n) (he : Z.card*unit ≤ E*n)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ w₀)
    (hs : ∀ x y, (touch (column F d x) (Z ∩ stripe n d y)).card ≤ b)
    (hm : ∀ x, (column F d x).card*unit ≤ Z.card*unit + H*n) :
    F.card*unit ≤ Z.card*unit + acrossSlope N s E (up unit (length k s)) v w₀ b H*n := by
  have ha : 0 < length k s := by unfold length; have := h.long; omega
  have hg := normalize_g ha n
  have ht := h.fan_shift (batch_g h) hv hs hm hw
  have hh {a : ℕ} : a ≤ up a N*n :=
    (up_ge (by omega)).trans (Nat.mul_le_mul_left _ hn)
  unfold acrossSlope
  apply ht.trans
  have hu : (2*Z.card+(w₀+s)*v)*unit ≤ Z.card*unit + (E+up ((w₀+s)*v*unit) N)*n := by
    nlinarith only [he,hh (a:=(w₀+s)*v*unit)]
  have hg' : s*(n/length k s)*unit ≤ s*up unit (length k s)*n := (mul_assoc ..).le.trans ((Nat.mul_le_mul_left s hg).trans (mul_assoc ..).symm.le)
  have h₁ := hh (a:=(2*s+1)*(b+s*v)*unit)
  have h₂ := hh (a:=(2*s-1)*b*unit)
  rw [add_mul _ _ n,max_mul_of_nonneg _ _ (Nat.zero_le _),add_mul _ _ n,
    min_mul_of_nonneg _ _ (Nat.zero_le _)]
  exact absorb h₁ hu h₂ hg'

theorem per_step (l : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hk : 4*s+2 ≤ k) (hg : Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) (atStep G s d)) :
    (atStep G s d).card*unit ≤ (Holes.allowed n A ((k-2*s-3)*d)).card*unit + stepSlope N k s Δ Q i*n := by
  have h := l.atlas
  have hsub : atStep G s d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have he := Reach.labels (k:=k) (s:=s) h (hN.trans hn) hq hi hu
  have hf := first_residual hg hs he hk
  unfold stepSlope
  dsimp only
  split
  · exact hf
  next hi' =>
    have hp := Nat.pos_of_ne_zero (fun he => hi' (.inl he))
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    have hu' := bound_second hg hN hn he (hg.fan_rate hi hp)
      (fun x => w_rate h hi hp hg.step_pos he x (by omega))
      (labels_stripe hs l hg hsub (hN.trans hn) hq hi hp hu (hg.fan_rate hi hp))
      (tail_all hs l hg hsub (hN.trans hn) hq hi hu (hg.fan_rate hi hp))
    exact (le_min hf hu').trans (by rw [min_add_add_left]; exact le_rfl)


def exactCost (N M k s Δ : ℕ) : ℕ :=
  if 0 < s ∧ 4*s+2 ≤ k ∧ Δ ≤ 110000 then
    allowance N M (k-2*s-3) (k-s-1) Δ +
      up (running (fun j => stepSlope N k s Δ M (j+1)) (M/(k-s-1))) N
  else Reach.exactCost N M k s Δ

variable {M : ℕ}

theorem direct (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*s+2 ≤ k) :
    (near G s).card*unit ≤ exactCost N M k s Δ * n^2 := by
  unfold exactCost
  split
  case isFalse => exact Reach.direct h hN hn hM hu hk
  rename_i h₀
  obtain ⟨hs,hk',hΔ⟩ := h₀
  let f := fun j => stepSlope N k s Δ M (j+1)
  have hh (j : ℕ) :
      (atStep G s (j+1)).card*unit ≤
        (Holes.allowed n A ((k-2*s-3)*(j+1))).card*unit + f j * n :=
    per_step h hN hn (by omega : 0 < M)
      (show (j+1)*n ≤ M*(j+1) from (Nat.mul_le_mul_left _ hM).trans_eq (mul_comm ..))
      hu hs hk' (h.make hk (Nat.succ_pos j))
  apply (Nat.mul_le_mul_right unit (h.range_cover hk)).trans
  rw [sum_mul]
  apply (sum_le_sum (fun j _ => hh j)).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,add_mul]
  apply Nat.add_le_add (amount h.atlas hu hΔ (by omega) hN hn hM _)
  rw [sq,← mul_assoc]
  apply Nat.mul_le_mul_right
  have hz : (∑ j ∈ range (n/(k-s-1)), f j) ≤ running f (M/(k-s-1)) := by
    rw [running_eq]
    exact sum_le_sum_of_subset (range_mono (Nat.div_le_div_right hM))
  exact hz.trans ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn))

def cost (N M k t Δ T : ℕ) : ℕ :=
  running (fun s => if T = 1 then exactCost N M k s Δ else bins N k s Δ T) t

theorem full_count (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hr : 0 < r)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) :
    (t*G.card)*unit ≤ (∑ S ∈ G, clipped t S)*unit + cost N M k t Δ r * n^2 := by
  have hh (s : ℕ) (hs : s ∈ range t) :
      (near G s).card*unit ≤ (if r = 1 then exactCost N M k s Δ else bins N k s Δ r) * n^2 := by
    have he : 3*s+2 ≤ k := by have := mem_range.mp hs; omega
    split
    · exact direct h hN hn hM hu he
    exact bin_count h hN hn hr hu he
  rw [← layers,add_mul,cost,running_eq]
  exact Nat.add_le_add_left (by simpa only [← sum_mul] using sum_le_sum hh) _

end ShortBound.Slope

end
end Conjectures.Erdos272


