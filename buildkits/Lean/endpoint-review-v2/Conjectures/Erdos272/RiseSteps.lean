module

public import Conjectures.Erdos272.RiseArc

/-! Accumulate costs by core step before summing over fringe layers. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Rise
open Holes CloseRows
open scoped Classical
variable {n k d s t g N M H Δ lo hi u : ℕ} {x a : ℤ} {A F G : Family} {S T Z V : Block}

open Reach
open Hit (Base laterG witness_fan column_fan norm_later)
variable {Q P Y : ℕ}

abbrev Valid (Δ lo hi u : ℕ) : Prop :=
  u=0 ∨ lo ≤ hi ∧ hi+1600 ≤ u ∧ u ≤ unit ∧
    4*Δ*unit < (u-1600)^2+2*(unit-(u-1600))*lo

def per (N k H s Δ Q i lo hi u P : ℕ) : ℕ :=
  let b := P + DawnReach.per N k H s Δ Q i lo hi
  if 0 < u ∧ 2*(s+1)*i*unit ≤ (unit-u)*N then
    let v := (Q-s*i)/(i*(k-2*s-1))
    min b (arc k s (laterG N k s H i (max v 1)) u P)
  else b

theorem per_step (hroom : Valid Δ lo hi u) (haveN : 625 ≤ N)
    (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hN : 150 ≤ N) (hn : N ≤ n) (hq : 0 < Q) (hi' : d*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) (atStep G s d))
    (hp : running (fun j => (atStep G j d).card) s*unit ≤ Y*unit+P*n) :
    running (fun j => (atStep G j d).card) (s+1)*unit ≤
      (Y+(Holes.allowed n A ((k-2*s-3)*d)).card)*unit + per N k H s Δ Q d lo hi u P*n := by
  have prior := DawnReach.per_step haveN hb l hH hD hN hn hq hi' hu hs hg
  have h₁ : running (fun j => (atStep G j d).card) (s+1)*unit ≤
      (Y+(Holes.allowed n A ((k-2*s-3)*d)).card)*unit +
      (P+DawnReach.per N k H s Δ Q d lo hi)*n := by
    rw [running]
    linarith only [hp,prior]
  unfold per
  dsimp only
  split
  case isFalse => exact h₁
  next hc =>
    have ho : Room Δ lo hi u := hroom.resolve_left hc.1.ne'
    obtain ⟨r,_,hr,hg'⟩ := push l.atlas (haveN.trans hn) hu hb ho
    have hrd : (s+1)*d ≤ r := by
      have hstep := hc.2.trans (Nat.mul_le_mul_left _ hn)
      have hs' := Nat.sub_add_cancel ho.2.2.1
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
    rw [min_mul_of_nonneg _ _ (Nat.zero_le n),← min_add_add_left]
    exact le_min h₁ (arcs hg hh hw hp hs (card_le_card hv) hy hw')

def stack (N M k H Δ lo hi u i : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => if s=0 ∨ M/(k-s-1) < i then 0 else
    per N k H s Δ M i lo hi u (stack N M k H Δ lo hi u i s)

def labels (n k d : ℕ) (A : Family) (s : ℕ) :=
  if s = 0 ∨ n/(k-s-1) < d then 0 else (Holes.allowed n A ((k-2*s-3)*d)).card

private theorem blank (h : Data n k A G a) (hk : 3*s+2 ≤ k)
    (hb : s=0 ∨ n/(k-s-1) < d) :
    running (fun j => (atStep G j d).card) (s+1) = 0 := by
  rw [running_eq]
  apply sum_eq_zero
  intro j hj
  have := mem_range.mp hj
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  obtain ⟨ht,hd⟩ := mem_filter.mp hs
  obtain ⟨hS,hf⟩ := mem_filter.mp ht
  have hw := h.fringe (by omega) hS
  have hc := h.big hS
  have hl := (core_longest (card_pos.mp (show 0 < S.card by omega))).ap.line
  have hsize : k-s-1 ≤ (core S).card-1 := by
    have := core_card S
    unfold f at hf
    omega
  have hu := (hl.bounds ((core_sub _).trans (h.inside (mem_union_left _ hS)))).2.2
  have hv : step (core S) ≤ n/(k-s-1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ hsize).trans hu.le
  omega

theorem tower (hroom : Valid Δ lo hi u) (haveN : 625 ≤ N)
    (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hn : N ≤ n) (hM : n ≤ M) (hd : 0 < d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) :
    running (fun j => (atStep G j d).card) t*unit ≤
      running (labels n k d A) t*unit + stack N M k H Δ lo hi u d t*n := by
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
    have hEq : running (labels n k d A) (s+1) =
        running (labels n k d A) s + (Holes.allowed n A ((k-2*s-3)*d)).card := by
      rw [running]
      exact congrArg (running (labels n k d A) s + ·) (ite_eq_right he)
    rw [stack,ite_eq_right h₁,hEq]
    exact per_step hroom haveN hb l hH hD (by omega) hn (by omega)
      ((Nat.mul_le_mul_left d hM).trans_eq (mul_comm ..)) hu (by omega)
      (l.make hse hd) (ih (by omega))
end ShortBound.Rise
end
end Conjectures.Erdos272
