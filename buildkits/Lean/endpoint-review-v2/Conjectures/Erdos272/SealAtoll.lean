module

public import Conjectures.Erdos272.SealReach
public import Conjectures.Erdos272.CrestArc
public import Conjectures.Erdos272.AtollPrior
public import Conjectures.Erdos272.AtollArchSteps

/-! Accumulate costs by core step before summing over fringe layers. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Atoll.SealRate
open Holes CloseRows
open scoped Classical
variable {n k d s t g N M H Δ lo hi u : ℕ} {x a : ℤ} {A F G : Family} {S T Z V : Block}

open Reach
open Crest (arc arcs floorPay blank)
open Hit (Base laterG witness_fan column_fan norm_later)
variable {Q P Y : ℕ}

def per (N k H s Δ Q i lo hi u P : ℕ) : ℕ :=
  let b := P + AtollReach.SealRate.per N u k H s Δ Q i lo hi
  if suitable N u s i then
    let v := Trestle.fee k s i Q Δ lo
    min b (arc k s (laterG N k s H i (max v 1)) (Terrace.shade N ((s+1)*i) Δ lo hi u) P (floorPay N k s i lo))
  else b

theorem per_step (hroom : Valid Δ lo hi u) (haveN : 300 ≤ N)
    (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hN : 150 ≤ N) (hn : N ≤ n) (hQ : n ≤ Q) (hq : 0 < Q) (hi' : d*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (zone n k s d A a) (atStep G s d))
    (hp : running (fun j => (atStep G j d).card) s*unit ≤ running (labels n k d A a) s*unit+P*n) :
    running (fun j => (atStep G j d).card) (s+1)*unit ≤
      (running (labels n k d A a) s+(zone n k s d A a).card)*unit + per N k H s Δ Q d lo hi u P*n := by
  have prior := AtollReach.SealRate.per_step haveN hb l hH hD hQ hroom hN hn hq hi' hu hs hg
  have h₁ : running (fun j => (atStep G j d).card) (s+1)*unit ≤
      (running (labels n k d A a) s+(zone n k s d A a).card)*unit +
      (P+AtollReach.SealRate.per N u k H s Δ Q d lo hi)*n := by
    rw [running]
    linarith only [hp,prior]
  unfold per
  dsimp only
  split
  case isFalse => exact h₁
  next hc =>
    have hg' := Terrace.palette_frame l.atlas haveN hn hb hu hroom hc
    let F := atStep G s d
    let Z := zone n k s d A a
    have hf : F ⊆ G := (filter_subset ..).trans (filter_subset ..)
    obtain ⟨V,hv,hy,hh⟩ := Terrace.palette l hg hf hg'
    let v := max (Trestle.fee k s d Q Δ lo) 1
    let w := min (min (n/length k s) (2*H)) (min d H*v)
    have ha : 0 < length k s := by unfold length; have := hg.long; omega
    have hw (z : ℤ) : (fans F z).card ≤ w := le_min
      (le_min (batch_g hg z) (witness_fan hg (hD.sub hf) z))
      (column_fan hg (hD.sub hf) (fun x z => (Trestle.fee_le l hg hf hQ (by omega) hu hb.low x z).trans (le_max_left ..)) z)
    have hw' : w*unit ≤ laterG N k s H d v*n := norm_later ha hN hn H d v
    rw [min_mul_of_nonneg _ _ (Nat.zero_le n),← min_add_add_left]
    exact le_min h₁ (arcs hg hh hw hp (lower_labels hb hn hg.long) (earlier_cap l hg.long hg.step_pos hw) hs (card_le_card hv) hy hw')

end ShortBound.Atoll.SealRate
end
end Conjectures.Erdos272

