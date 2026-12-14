module

public import Conjectures.Erdos272.CrestArc
public import Conjectures.Erdos272.BasinPrior
public import Conjectures.Erdos272.BasinArchSteps

/-! Accumulate costs by core step before summing over fringe layers. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n k d s t g N M H Δ lo hi u : ℕ} {x a : ℤ} {A F G : Family} {S T Z V : Block}

open Reach
open Crest (arc arcs floorPay blank)
open Hit (Base laterG witness_fan column_fan norm_later)
variable {Q P Y : ℕ}

def per (N k H s Δ Q i lo hi u P : ℕ) : ℕ :=
  let b := P + BasinReach.per N u k H s Δ Q i lo hi
  if suitable N u s i then
    let v := fanBound k s i Q
    min b (arc k s (laterG N k s H i (max v 1)) u P (floorPay N k s i lo))
  else b

theorem per_step (hroom : Valid Δ lo hi u) (haveN : 400 ≤ N)
    (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hN : 150 ≤ N) (hn : N ≤ n) (hQ : n ≤ Q) (hq : 0 < Q) (hi' : d*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (zone n k s d A a) (atStep G s d))
    (hp : running (fun j => (atStep G j d).card) s*unit ≤ running (labels n k d A a) s*unit+P*n) :
    running (fun j => (atStep G j d).card) (s+1)*unit ≤
      (running (labels n k d A a) s+(zone n k s d A a).card)*unit + per N k H s Δ Q d lo hi u P*n := by
  have prior := BasinReach.per_step haveN hb l hH hD hQ hroom hN hn hq hi' hu hs hg
  have h₁ : running (fun j => (atStep G j d).card) (s+1)*unit ≤
      (running (labels n k d A a) s+(zone n k s d A a).card)*unit +
      (P+BasinReach.per N u k H s Δ Q d lo hi)*n := by
    rw [running]
    linarith only [hp,prior]
  unfold per
  dsimp only
  split
  case isFalse => exact h₁
  next hc =>
    obtain ⟨r,hrd,hr,hg'⟩ := gap l.atlas haveN hn hu hb hroom hc
    let F := atStep G s d
    let Z := zone n k s d A a
    have hf : F ⊆ G := (filter_subset ..).trans (filter_subset ..)
    obtain ⟨V,hv,hv',hh⟩ := Pine.palette l hg hf hg' hrd
    have hy : V.card*unit ≤ u*n := by
      nlinarith only [hr,Nat.mul_le_mul_right unit hv']
    let v := max (fanBound k s d Q) 1
    let w := min (min (n/length k s) (2*H)) (min d H*v)
    have ha : 0 < length k s := by unfold length; have := hg.long; omega
    have hw (z : ℤ) : (fans F z).card ≤ w := le_min
      (le_min (batch_g hg z) (witness_fan hg (hD.sub hf) z))
      (column_fan hg (hD.sub hf) (fun x z => (fan_rate hg hi' hg.step_pos x z rfl).trans (le_max_left ..)) z)
    have hw' : w*unit ≤ laterG N k s H d v*n := norm_later ha hN hn H d v
    rw [min_mul_of_nonneg _ _ (Nat.zero_le n),← min_add_add_left]
    exact le_min h₁ (arcs hg hh hw hp (lower_labels hb hn hg.long) (earlier_cap l hg.long hg.step_pos hw) hs (card_le_card hv) hy hw')

def stack (N M k H Δ lo hi u i : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => if s=0 ∨ M/(k-s-1) < i then 0 else
    per N k H s Δ M i lo hi u (stack N M k H Δ lo hi u i s)

theorem tower (hroom : Valid Δ lo hi u) (haveN : 400 ≤ N)
    (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hn : N ≤ n) (hM : n ≤ M) (hd : 0 < d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) :
    running (fun j => (atStep G j d).card) t*unit ≤
      running (labels n k d A a) t*unit + stack N M k H Δ lo hi u d t*n := by
  induction t with
  | zero => simp [running,stack]
  | succ s ih =>
    have hse : 3*s+2 ≤ k := by omega
    by_cases he : s=0 ∨ n/(k-s-1) < d
    · rw [blank l hse he,zero_mul]
      exact Nat.zero_le _
    have h₁ : ¬(s=0 ∨ M/(k-s-1) < d) := by
      have : n/(k-s-1) ≤ M/(k-s-1) := Nat.div_le_div_right hM
      omega
    have hEq : running (labels n k d A a) (s+1) =
        running (labels n k d A a) s + (zone n k s d A a).card := by
      rw [running]
      exact congrArg (running (labels n k d A a) s + ·) (ite_eq_right he)
    rw [stack,ite_eq_right h₁,hEq]
    exact per_step hroom haveN hb l hH hD (by omega) hn hM (by omega)
      ((Nat.mul_le_mul_left d hM).trans_eq (mul_comm ..)) hu (by omega)
      (Basin.make l hse hd) (ih (by omega))
end ShortBound.Basin
end
end Conjectures.Erdos272
