module

public import Conjectures.Erdos272.GulfAtoll
public import Conjectures.Erdos272.SleetSplit
public import Conjectures.Erdos272.AtollSteps

/-! Use the common endpoint count whenever the exterior is short. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Sleet.GulfRate
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}

open Atoll (Valid zone labels secured fanBound fan_rate gap)
open Reach
variable {lo hi : ℕ}
open Hit (Base laterG witness_fan column_fan norm_later)
variable {Q P Y : ℕ}

def per (N k H s Δ Q i lo hi u P : ℕ) : ℕ :=
  let b := Atoll.GulfRate.per N k H s Δ Q i lo hi u P
  if secured N Q k s i hi u then
    let X := laterG N k s H i (max (Trestle.fee k s i Q Δ lo) 1)
    min b (P+Terrace.shade N ((s+1)*i) Δ lo hi u+(2*s+2*i+hi*Q/unit)*X)
  else b

theorem per_step (hroom : Valid Δ lo hi u) (haveN : 300 ≤ N)
    (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hN : 150 ≤ N) (hn : N ≤ n) (hQ : n ≤ Q) (hq : 0 < Q) (hi' : d*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (zone n k s d A a) (atStep G s d))
    (hp : running (fun j => (atStep G j d).card) s*unit ≤ running (Atoll.labels n k d A a) s*unit+P*n) :
    running (fun j => (atStep G j d).card) (s+1)*unit ≤
      (running (Atoll.labels n k d A a) s+(zone n k s d A a).card)*unit + per N k H s Δ Q d lo hi u P*n := by
  have h₁ := Atoll.GulfRate.per_step hroom haveN hb l hH hD hN hn hQ hq hi' hu hs hg hp
  unfold per
  dsimp only
  split
  case isFalse => exact h₁
  next hc =>
    have hg' := Terrace.palette_frame l.atlas haveN hn hb hu hroom hc.1.2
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
    apply le_min h₁
    have hsafe := Atoll.safe l.atlas haveN hn hQ hu hb hroom hc
    have he : (exterior n A).card ≤ hi*Q/unit :=
      (Nat.le_div_iff_mul_le unit_pos).mpr (hb.high.trans (Nat.mul_le_mul_left _ hQ))
    have hq' := Nat.mul_le_mul_right unit ((spread l hg hf hsafe hw hh).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right w (Nat.add_le_add_left he _)) _))
    have ht := Nat.mul_le_mul_left (2*s+2*d+hi*Q/unit) hw'
    rw [running]
    nlinarith only [hq',ht,hp,hy,Nat.mul_le_mul_right unit (card_le_card hv)]

end ShortBound.Sleet.GulfRate
end
end Conjectures.Erdos272

