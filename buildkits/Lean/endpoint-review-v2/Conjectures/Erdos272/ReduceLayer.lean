module

public import Conjectures.Erdos272.LayerCost

/-! Per-step packing with a variable minimum board size. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Mid
open Holes CloseRows
variable {a : ℤ} {Q i Δ L z₀ r N v E w₀ : ℕ} {Z : Block}

theorem span_lower (hn : 2000 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d) :
    spanRate k s Q i * n ≤ unit * min ((k-2*s-3)*d) (n/2) := by
  let u := k-2*s-3
  have h₁ : spanRate k s Q i * Q ≤ u*i*unit :=
    (Nat.mul_le_mul_right Q (min_le_right ..)).trans (Nat.div_mul_le_self _ Q)
  have h₂ : spanRate k s Q i * n ≤ unit * (u*d) := by
    apply mul_cancel hq
    nlinarith only [Nat.mul_le_mul_right n h₁, Nat.mul_le_mul_left (u*unit) hi]
  have h₃ : spanRate k s Q i * n ≤ unit * (n/2) := by
    have h₄ : spanRate k s Q i ≤ 490000 := min_le_left ..
    apply (Nat.mul_le_mul_right n h₄).trans
    unfold unit
    omega
  rcases le_total (u*d) (n/2) with he|he
  · rwa [min_eq_left he]
  rwa [min_eq_right he]

private theorem monotone {x y z : ℕ} (h₁ : x ≤ y) (h₂ : 2*y ≤ z) :
    2*x*z + 2*y*y ≤ 2*y*z+2*x*x := by
  zify at h₁ h₂ ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁)
    (sub_nonneg.mpr (show (x:ℤ)+y ≤ z by omega))]

private theorem threshold {D z : ℕ} (hn : 0 < n) (hu : D*unit ≤ 4*Δ*n^2)
    (hz : z*n ≤ unit * L) (hl : 2*L ≤ n)
    (hp : 4*Δ*unit+2*z*z < 2*z*unit) :
    D+2*L*L < 2*L*n := by
  have he := monotone (z:=unit*n) hz (by nlinarith only [Nat.mul_le_mul_left unit hl])
  have hu' := Nat.mul_le_mul_right unit hu
  have hp' := Nat.mul_lt_mul_of_pos_right hp (show 0 < n^2 by positivity)
  apply Nat.lt_of_mul_lt_mul_right (a:=unit^2)
  nlinarith only [he,hu',hp']

private theorem degree_ratio {D e z : ℕ} (hn : 0 < n) (hu : D*unit ≤ 4*Δ*n^2)
    (hz : z*n ≤ unit * L) (he : 2*L*e ≤ D) (hp : 0 < z) :
    e*unit ≤ up (2*Δ*unit) z*n := by
  have h₀ := up_ge (a:=2*Δ*unit) hp
  apply mul_cancel (show 0 < 2*z*n by positivity)
  nlinarith only [Nat.mul_le_mul_right (2*e) hz,Nat.mul_le_mul_right unit he,hu,
    Nat.mul_le_mul_right (2*n^2) h₀]

theorem labels (h : Atlas n A a) (hn : 2000 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    (Holes.allowed n A ((k-2*s-3)*d)).card*unit ≤ labelRate Δ (spanRate k s Q i)*n := by
  unfold labelRate
  split
  next hp =>
    let L := min ((k-2*s-3)*d) (n/2)
    have hh : 2*L ≤ n := by have : L ≤ n/2 := min_le_right ..; omega
    have hz := span_lower (k:=k) (s:=s) hn hq hi
    have hp' : 0 < spanRate k s Q i := by
      by_contra! ht
      rw [show spanRate k s Q i = 0 by omega] at hp
      simp at hp
    have ht := threshold (by omega) hu hz hh hp
    have he := h.allowed_bound (L:=L) (by omega) ht
    have hs : Holes.allowed n A ((k-2*s-3)*d) ⊆ Holes.allowed n A L := by
      intro x hx
      obtain ⟨hx,hy⟩ := Holes.mem_allowed.mp hx
      exact Holes.mem_allowed.mpr ⟨hx,(min_le_left ..).trans hy⟩
    exact (Nat.mul_le_mul_right unit (card_le_card hs)).trans
      (degree_ratio (by omega) hu hz he hp')
  have hs := (card_le_card (show Holes.allowed n A ((k-2*s-3)*d) ⊆ board n from
    filter_subset ..)).trans_eq (card_board n)
  rw [mul_comm unit n]
  exact Nat.mul_le_mul_right unit hs


def acrossRate (N s E g v w : ℕ) : ℕ :=
  2*E+s*g+up ((2*s+2)*((w+s)*v)*unit) N

def rate (N k s Δ Q i : ℕ) : ℕ :=
  let a := k-2*s-1
  let E := labelRate Δ (spanRate k s Q i)
  let g := up unit a
  let v := (Q+i)/(i*a)
  let w := E*Q/(i*unit)+2
  let r := firstRate s E g
  if i = 0 then r else min r (acrossRate N s E g v w)


def allowance (N k s Δ T : ℕ) : ℕ :=
  let Q := quotient k s T
  if s = 0 then 0 else up (running (rate N k s Δ Q) T) Q

def cost (N k t Δ T : ℕ) : ℕ :=
  running (fun s => allowance N k s Δ T) t


theorem bound_second (h : Batch n k s d Z G) (hN : 2000 ≤ N) (hn : N ≤ n) (he : Z.card*unit ≤ E*n)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v)
    (hw : ∀ x, (Z ∩ stripe n d x).card ≤ w₀) :
    G.card*unit ≤ acrossRate N s E (up unit (length k s)) v w₀*n := by
  have ha : 0 < length k s := by unfold length; have := h.long; omega
  have hg := normalize_g ha n
  have ht := h.linear (batch_g h) hv hw
  have hh {a : ℕ} : a ≤ up a N*n :=
    (up_ge (by omega)).trans (Nat.mul_le_mul_left _ hn)
  unfold acrossRate
  nlinarith only [Nat.mul_le_mul_right unit ht,he,Nat.mul_le_mul_left s hg,
    hh (a:=(2*s+2)*((w₀+s)*v)*unit)]


theorem per_step (h : Atlas n A a) (hN : 2000 ≤ N) (hn : N ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) G) :
    G.card*unit ≤ rate N k s Δ Q i*n := by
  have he := labels (k:=k) (s:=s) h (hN.trans hn) hq hi hu
  have hf := bound_first hg hs he
  unfold rate
  dsimp only
  split
  · exact hf
  next hi' =>
    have hp := Nat.pos_of_ne_zero hi'
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact le_min hf (bound_second hg hN hn he (v_rate hg hi hp)
      (fun x => w_rate h hi hp hg.step_pos he x (by omega)))


theorem count (h : Data n k A G a) (hN : 2000 ≤ N) (hn : N ≤ n) (hr : 0 < r)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*s+2 ≤ k) :
    (near G s).card*unit ≤ allowance N k s Δ r * n^2 := by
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
      per_step h.atlas hN hn hq hi hu (Nat.pos_of_ne_zero hs) (h.make hk (Nat.succ_pos j)))
  rw [← sum_mul,← running_eq (rate N k s Δ Q)] at hw
  apply mul_cancel hq
  apply (Nat.mul_le_mul_right Q (Nat.mul_le_mul_right unit (h.range_cover hk))).trans
  apply hw.trans
  unfold allowance
  dsimp only
  rw [ite_eq_right hs]
  rw [mul_right_comm _ (n^2)]
  exact Nat.mul_le_mul_right _ (up_ge hq)


theorem full_count (h : Data n k A G a) (hN : 2000 ≤ N) (hn : N ≤ n) (hr : 0 < r)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) :
    (t*G.card)*unit ≤ (∑ S ∈ G, clipped t S)*unit + cost N k t Δ r * n^2 := by
  have hh (s : ℕ) (hs : s ∈ range t) := count (s:=s) h hN hn hr hu
    (by have := mem_range.mp hs; omega)
  rw [← layers,add_mul,cost,running_eq]
  exact Nat.add_le_add_left (by simpa only [← sum_mul] using sum_le_sum hh) _


end ShortBound.Mid

end
end Conjectures.Erdos272
