module

public import Conjectures.Erdos272.PineArchSteps
public import Conjectures.Erdos272.Pine

/-! The simultaneous interval bound competes with the original column bound at each step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


open scoped Classical
namespace ShortBound.Crown
open Holes CloseRows Reach
open Hit (Base laterG witness_fan column_fan norm_later)
open Pine (allowance amount)
variable {n k s t d H N M Q L Δ lo hi u : ℕ} {F G A : Family} {a : ℤ}

abbrev Valid (Δ u : ℕ) : Prop :=
  u = 0 ∨ 1400 ≤ u ∧ u ≤ unit ∧ 4*Δ*unit+(2*u+1400-unit)^2 < (u-1400)^2

def per (N k H s Δ Q i lo hi u : ℕ) : ℕ :=
  let b := Arch.per N k H s Δ Q i lo hi
  if 0 < u ∧ 2*(s+1)*i*unit ≤ (unit-u)*N then
    let v := (Q-s*i)/(i*(k-2*s-1))
    min b ((Pine.units k s-1)*u + (3*s+2)*laterG N k s H i (max v 1))
  else b

theorem per_step (hroom : Valid Δ u) (haveN : 740 ≤ N)
    (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hN : 150 ≤ N) (hn : N ≤ n) (hq : 0 < Q) (hi' : d*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) (atStep G s d)) :
    (atStep G s d).card*unit ≤ (Holes.allowed n A ((k-2*s-3)*d)).card*unit +
      per N k H s Δ Q d lo hi u*n := by
  have prior := Arch.per_step haveN hb l hH hD hN hn hq hi' hu hs hg
  unfold per
  dsimp only
  split
  case isFalse => exact prior
  next hc =>
    have ho : Pine.Room Δ u := hroom.resolve_left hc.1.ne'
    obtain ⟨r,_,hr,hg'⟩ := Pine.push l.atlas (haveN.trans hn) hu ho
    have hrd : (s+1)*d ≤ r := by
      have hstep := hc.2.trans (Nat.mul_le_mul_left _ hn)
      have hs' := Nat.sub_add_cancel ho.2.1
      apply mul_cancel (show 0 < 2*unit by decide)
      nlinarith only [hr,hstep,congrArg (fun v => v*n) hs']
    let F := atStep G s d
    let Z := Holes.allowed n A ((k-2*s-3)*d)
    have hf : F ⊆ G := (filter_subset ..).trans (filter_subset ..)
    obtain ⟨V,hv,hv',hh⟩ := Pine.palette l hg hf hg' hrd
    have hy : V.card*unit ≤ u*n := by
      nlinarith only [hr,Nat.mul_le_mul_right unit hv']
    let v := max ((Q-s*d)/(d*(k-2*s-1))) 1
    let w := min (min (n/length k s) (2*H)) (min d H*v)
    have ha : 0 < length k s := by unfold length; have := hg.long; omega
    have hw (z : ℤ) : (fans F z).card ≤ w := le_min
      (le_min (batch_g hg z) (witness_fan hg (hD.sub hf) z))
      (column_fan hg (hD.sub hf) (fun x z => (hg.fan_rate hi' hg.step_pos x z).trans (le_max_left ..)) z)
    have hw' : w*unit ≤ laterG N k s H d v*n := norm_later ha hN hn H d v
    have hc' := Pine.counting hg hh hw
    have hf' : Pine.units k s-1+1 = Pine.units k s := by unfold Pine.units; omega
    rw [min_mul_of_nonneg _ _ (Nat.zero_le n),← min_add_add_left]
    refine le_min prior ?_
    change F.card*unit ≤ Z.card*unit + ((Pine.units k s-1)*u+(3*s+2)*laterG N k s H d v)*n
    change F.card ≤ Pine.units k s*V.card + (3*s+2)*w at hc'
    have hv'' : V.card ≤ Z.card := card_le_card hv
    nlinarith only [Nat.mul_le_mul_right unit hv'',Nat.mul_le_mul_right unit hc',
      Nat.mul_le_mul_left (Pine.units k s-1) hy,Nat.mul_le_mul_left (3*s+2) hw',
      congrArg (fun a => a*V.card*unit) hf']

def exactCost (N M k H s Δ lo hi u : ℕ) : ℕ :=
  if 0 < s ∧ 2*s+4 ≤ k then
    Pine.allowance N M (k-2*s-3) (k-s-1) Δ hi +
      up (running (fun j => per N k H s Δ M (j+1) lo hi u) (M/(k-s-1))) N
  else Reach.exactCost N M k s Δ

theorem direct (hroom : Valid Δ u) (haveN : 740 ≤ N) (hb : Pine.Band n A lo hi) (h : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*s+2 ≤ k) :
    (near G s).card*unit ≤ exactCost N M k H s Δ lo hi u * n^2 := by
  unfold exactCost
  split
  case isFalse => exact Reach.direct h hN hn hM hu hk
  next h₀ =>
    obtain ⟨hs,hg⟩ := h₀
    let f := fun j => per N k H s Δ M (j+1) lo hi u
    have hh (j : ℕ) :
        (atStep G s (j+1)).card*unit ≤
          (Holes.allowed n A ((k-2*s-3)*(j+1))).card*unit + f j*n :=
      per_step hroom haveN hb h hH hD hN hn (by omega : 0 < M)
        (show (j+1)*n ≤ M*(j+1) from (Nat.mul_le_mul_left _ hM).trans_eq (mul_comm ..))
        hu hs (h.make hk (Nat.succ_pos j))
    apply (Nat.mul_le_mul_right unit (h.range_cover hk)).trans
    rw [sum_mul]
    apply (sum_le_sum (fun j _ => hh j)).trans
    rw [sum_add_distrib,← sum_mul,← sum_mul,add_mul]
    apply Nat.add_le_add (Pine.amount hb h.atlas hu (by omega) hN hn hM _)
    rw [sq,← mul_assoc]
    apply Nat.mul_le_mul_right
    have hz : (∑ j ∈ range (n/(k-s-1)), f j) ≤ running f (M/(k-s-1)) := by
      rw [running_eq]
      exact sum_le_sum_of_subset (range_mono (Nat.div_le_div_right hM))
    exact hz.trans ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn))

def cost (N M k H t Δ lo hi u : ℕ) := running (fun s => exactCost N M k H s Δ lo hi u) t
end ShortBound.Crown
end
end Conjectures.Erdos272
