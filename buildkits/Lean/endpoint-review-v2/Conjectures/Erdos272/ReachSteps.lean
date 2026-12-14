module

public import Conjectures.Erdos272.ReachLabel
public import Conjectures.Erdos272.ProbeRate
public import Conjectures.Erdos272.ReachLevels

/-! Combine exact summation over steps with normalized step ranges. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Reach
open Holes CloseRows
open ShortBound.Probe (first first_bound)
variable {a : ℤ} {Q i Δ L z₀ r N v E w₀ : ℕ} {Z : Block}

def acrossRate (N s E g v w b M : ℕ) : ℕ :=
  max (up ((2*s+1)*(b+s*v)*unit) N)
    (min M (2*E+up ((w+s)*v*unit) N) + up ((2*s-1)*b*unit) N) + s*g

def rate (N k s Δ Q i : ℕ) : ℕ :=
  let a := k-2*s-1
  let E := label Δ (spanRate k s Q i)
  let g := up unit a
  let v := (Q-s*i)/(i*a)
  let w := E*Q/(i*unit)+2
  let r := first k s E g
  if i = 0 ∨ 14 < v then r else min r (acrossRate N s E g v w
    (running (wAt k s Δ Q i) v) (running (labelAt k s Δ Q i) v))


def bins (N k s Δ T : ℕ) : ℕ :=
  let Q := quotient k s T
  if s = 0 then 0 else up (running (rate N k s Δ Q) T) Q

def binCost (N k t Δ T : ℕ) : ℕ :=
  running (fun s => bins N k s Δ T) t


theorem bound_second {b H : ℕ} (h : Batch n k s d Z F) (hN : 150 ≤ N)
    (hn : N ≤ n) (he : Z.card*unit ≤ E*n)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ w₀)
    (hs : ∀ x y, (touch (column F d x) (Z ∩ stripe n d y)).card ≤ b)
    (hm : ∀ x, (column F d x).card*unit ≤ H*n) :
    F.card*unit ≤ acrossRate N s E (up unit (length k s)) v w₀ b H*n := by
  have ha : 0 < length k s := by unfold length; have := h.long; omega
  have hg := normalize_g ha n
  have ht := h.fan_total (batch_g h) hv hs hm hw
  have hh {a : ℕ} : a ≤ up a N*n :=
    (up_ge (by omega)).trans (Nat.mul_le_mul_left _ hn)
  unfold acrossRate
  apply ht.trans
  rw [add_mul _ _ n,max_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply Nat.add_le_add
  · apply max_le_max hh
    rw [add_mul _ _ n,min_mul_of_nonneg _ _ (Nat.zero_le _)]
    refine Nat.add_le_add (min_le_min le_rfl ?_) hh
    nlinarith only [he,hh (a:=(w₀+s)*v*unit)]
  exact (mul_assoc ..).le.trans ((Nat.mul_le_mul_left s hg).trans (mul_assoc ..).symm.le)

theorem per_step (l : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) (atStep G s d)) :
    (atStep G s d).card*unit ≤ rate N k s Δ Q i*n := by
  have h := l.atlas
  have hsub : atStep G s d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have he := labels (k:=k) (s:=s) h (hN.trans hn) hq hi hu
  have hf := first_bound hg hs he
  unfold rate
  dsimp only
  split
  · exact hf
  next hi' =>
    have hp := Nat.pos_of_ne_zero (fun he => hi' (.inl he))
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact le_min hf (bound_second hg hN hn he (hg.fan_rate hi hp)
      (fun x => w_rate h hi hp hg.step_pos he x (by omega))
      (labels_stripe hs l hg hsub (hN.trans hn) hq hi hp hu (hg.fan_rate hi hp))
      (labels_all hs l hg hsub (hN.trans hn) hq hi hu (hg.fan_rate hi hp)))


theorem bin_count (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hr : 0 < r)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*s+2 ≤ k) :
    (near G s).card*unit ≤ bins N k s Δ r * n^2 := by
  by_cases hs : s = 0
  · have he : near G s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hS,hs'⟩ := mem_filter.mp hS
      have := h.fringe (by omega) hS
      omega
    simp [he]
  have ha : 0 < k-s-1 := by omega
  let Q := quotient k s r
  have hq : 0 < Q := Nat.mul_pos hr ha
  have hd : n/(k-s-1)*Q ≤ r*n := by
    unfold Q quotient
    nlinarith only [Nat.mul_le_mul_left r (Nat.div_mul_le_self n (k-s-1))]
  have hw := rescale (fun j => (atStep G s (j+1)).card * unit)
    (rate N k s Δ Q) (by omega) hq hd (fun i j hi =>
      per_step h hN hn hq hi hu (Nat.pos_of_ne_zero hs) (h.make hk (Nat.succ_pos j)))
  rw [← sum_mul,← running_eq (rate N k s Δ Q)] at hw
  apply mul_cancel hq
  apply (Nat.mul_le_mul_right Q (Nat.mul_le_mul_right unit (h.range_cover hk))).trans
  apply hw.trans
  unfold bins
  dsimp only
  rw [ite_eq_right hs]
  rw [mul_right_comm _ (n^2)]
  exact Nat.mul_le_mul_right _ (up_ge hq)


def exactCost (N M k s Δ : ℕ) : ℕ :=
  if s = 0 then 0 else
    up (running (fun j => rate N k s Δ M (j+1)) (M/(k-s-1))) N

variable {M : ℕ}

theorem direct (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*s+2 ≤ k) :
    (near G s).card*unit ≤ exactCost N M k s Δ * n^2 := by
  by_cases hs : s = 0
  · have he : near G s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hS,hs'⟩ := mem_filter.mp hS
      have := h.fringe (by omega) hS
      omega
    simp [he]
  let f := fun j => rate N k s Δ M (j+1)
  have hh (j : ℕ) :
      (atStep G s (j+1)).card*unit ≤ f j * n :=
    per_step h hN hn (by omega : 0 < M)
      (show (j+1)*n ≤ M*(j+1) from (Nat.mul_le_mul_left _ hM).trans_eq (mul_comm ..))
      hu (Nat.pos_of_ne_zero hs) (h.make hk (Nat.succ_pos j))
  apply (Nat.mul_le_mul_right unit (h.range_cover hk)).trans
  rw [sum_mul]
  apply (sum_le_sum (fun j _ => hh j)).trans
  rw [← sum_mul,exactCost,ite_eq_right hs,sq,← mul_assoc]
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

end ShortBound.Reach

end
end Conjectures.Erdos272

