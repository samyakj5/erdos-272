module

public import Conjectures.Erdos272.MapleProbe
public import Conjectures.Erdos272.MapleExterior

/-! Sharper direct and shared charges over the whole range of deficits. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace ShortBound.Maple
open Holes CloseRows Reach
open Hit (Base laterG)
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ}
variable {a : ℤ} {Q i Δ L r N v E w₀ H M : ℕ} {Z : Block}

def stepSlope (mode : Bool) (N k H s Δ Q i : ℕ) : ℕ :=
  let a := k-2*s-1
  let E := Reach.label Δ (spanRate k s Q i)
  let v := (Q-s*i)/(i*a)
  let L := if mode then E else 0
  let r := residual k s E L (laterG N k s H i (max v 1))
  if i = 0 ∨ 14 < v then r else min r (Cedar.across N s
    (L + if 1 < v then labelAt k s Δ Q i 1 else 0) (laterG N k s H i v) v
    (running (wAt k s Δ Q i) v) (running (fun j => wAt k s Δ Q i (j+2)) (v-2)))

private theorem debit {u e x y p : ℕ} (hd : x ≤ u+L*n) (he : y ≤ x+e*n+p) :
    y ≤ u+(L+e)*n+p := by
  rw [add_mul,← add_assoc]
  exact he.trans (Nat.add_le_add_right (Nat.add_le_add_right hd _) _)

theorem per_step (mode : Bool) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H) (hN : 150 ≤ N) (hn : N ≤ n) (hq : 0 < Q) (hi : d*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) (atStep G s d)) :
    (atStep G s d).card*unit ≤ (if mode then 0 else (Holes.allowed n A ((k-2*s-3)*d)).card)*unit + stepSlope mode N k H s Δ Q d*n := by
  have h := l.atlas
  have hsub : atStep G s d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have he := Reach.labels (k:=k) (s:=s) h (hN.trans hn) hq hi hu
  let L := if mode then Reach.label Δ (spanRate k s Q d) else 0
  let U := (if mode then 0 else (Holes.allowed n A ((k-2*s-3)*d)).card)*unit
  have hd : (Holes.allowed n A ((k-2*s-3)*d)).card*unit ≤ U + L*n := by
    cases mode <;> simp [U,L,he]
  have hp := hg.step_pos
  have hf := first_residual hg hs he hd (hg.fan_rate hi hp) hN hn hH (hD.sub hsub)
  unfold stepSlope
  dsimp only
  by_cases hy : d = 0 ∨ 14 < (Q-s*d)/(d*(k-2*s-1))
  · rw [ite_eq_left hy]
    exact hf
  · rw [ite_eq_right hy,min_mul_of_nonneg _ _ (Nat.zero_le _)]
    have hu' := bound_second hg (hD.sub hsub) hN hn (hg.fan_rate hi hp)
      (labels_stripe hs l hg hsub (hN.trans hn) hq hi hp hu (hg.fan_rate hi hp))
      (fun x => debit hd (Cedar.column_cap hs l hg hsub (hN.trans hn) hq hi hp hu (hg.fan_rate hi hp) x))
    exact (le_min hf hu').trans (by rw [min_add_add_left]; exact le_rfl)



def modeCost (mode : Bool) (N M k H s Δ : ℕ) :=
  (if mode then 0 else allowance N M (k-2*s-3) (k-s-1) Δ) +
      up (running (fun j => stepSlope mode N k H s Δ M (j+1)) (M/(k-s-1))) N

theorem mode_bound (mode : Bool) (h : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s) (hk : 3*s+2 ≤ k) (hp : 2*s+4 ≤ k) :
    (near G s).card*unit ≤ modeCost mode N M k H s Δ * n^2 := by
  let f := fun j => stepSlope mode N k H s Δ M (j+1)
  have hh (j : ℕ) :
      (atStep G s (j+1)).card*unit ≤
        (if mode then 0 else (Holes.allowed n A ((k-2*s-3)*(j+1))).card)*unit + f j * n :=
    per_step mode h hH hD hN hn (by omega : 0 < M)
      (show (j+1)*n ≤ M*(j+1) from (Nat.mul_le_mul_left _ hM).trans_eq (mul_comm ..))
      hu hs (h.make hk (Nat.succ_pos j))
  apply (Nat.mul_le_mul_right unit (h.range_cover hk)).trans
  rw [sum_mul]
  apply (sum_le_sum (fun j _ => hh j)).trans
  rw [modeCost,sum_add_distrib,← sum_mul,← sum_mul,add_mul]
  apply Nat.add_le_add
  · cases mode
    · exact amount h.atlas hu (by omega) hN hn hM _
    simp
  rw [sq,← mul_assoc]
  apply Nat.mul_le_mul_right
  have hz : (∑ j ∈ range (n/(k-s-1)), f j) ≤ running f (M/(k-s-1)) := by
    rw [running_eq]
    exact sum_le_sum_of_subset (range_mono (Nat.div_le_div_right hM))
  exact hz.trans ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn))

def exactCost (N M k H s Δ : ℕ) : ℕ :=
  if 0 < s ∧ 2*s+4 ≤ k then
    min (modeCost false N M k H s Δ) (modeCost true N M k H s Δ)
  else Reach.exactCost N M k s Δ

theorem direct (h : Data n k A G a) (hH : 0 < H) (hD : Base G H) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*s+2 ≤ k) :
    (near G s).card*unit ≤ exactCost N M k H s Δ * n^2 := by
  unfold exactCost
  split
  case isFalse => exact Reach.direct h hN hn hM hu hk
  next hb =>
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact le_min (mode_bound false h hH hD hN hn hM hu hb.1 hk hb.2)
      (mode_bound true h hH hD hN hn hM hu hb.1 hk hb.2)

def cost (N M k H t Δ : ℕ) := running (fun s => exactCost N M k H s Δ) t
end ShortBound.Maple
end
end Conjectures.Erdos272
