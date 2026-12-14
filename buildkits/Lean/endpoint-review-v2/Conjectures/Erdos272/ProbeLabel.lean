module

public import Conjectures.Erdos272.ReduceFineStep

/-! Label estimates with integer rounding for boards from 1,500. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Probe
set_option maxRecDepth 4096
open Holes CloseRows
variable {a : ℤ} {Q i Δ L z₀ r N v E w₀ D : ℕ} {Z : Block}

theorem span_lower (hn : 1500 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d) :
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

theorem basic_labels (h : Atlas n A a) (hn : 1500 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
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


theorem between (hn : 1500 ≤ n) (hz : z₀*n ≤ unit*L) :
    ∃ y : ℕ, y ≤ L ∧ z₀*n ≤ unit*y ∧ unit*y ≤ (z₀+667)*n := by
  refine ⟨up (z₀*n) unit,?_,?_,?_⟩
  · unfold up unit at *
    omega
  · rw [mul_comm unit]
    exact up_ge (by decide)
  rw [mul_comm unit,add_mul]
  have ha := Nat.div_mul_le_self (z₀*n+unit-1) unit
  unfold up unit at *
  omega

theorem precise_threshold (hn : 0 < n) (hu : D*unit ≤ 4*Δ*n^2)
    (hz : z₀*n ≤ unit * L) (hl : 2*L ≤ n)
    (hp : 4*Δ*unit+z₀^2 < 2*z₀*unit) :
    D+L^2 < 2*L*n := by
  have he : 2*(z₀*n)*(unit*n)+(unit*L)^2 ≤ 2*(unit*L)*(unit*n)+(z₀*n)^2 := by
    zify at hz hl ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz)
      (sub_nonneg.mpr (show (z₀:ℤ)*n+(unit:ℤ)*L ≤ 2*(unit:ℤ)*n by
        nlinarith only [hz,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℤ) unit),
          mul_nonneg (Nat.cast_nonneg (α:=ℤ) unit) (Nat.cast_nonneg n)]))]
  have hu' := Nat.mul_le_mul_right unit hu
  have hp' := Nat.mul_lt_mul_of_pos_right hp (show 0 < n^2 by positivity)
  apply Nat.lt_of_mul_lt_mul_right (a:=unit^2)
  nlinarith only [he,hu',hp']

theorem coarse (hn : 0 < n) (hu : D*unit ≤ 4*Δ*n^2)
    (hz : z₀*n ≤ unit*L) (hy : unit*L ≤ (z₀+667)*n)
    (hp : 0 < z₀) (he : 4*L*e ≤ D+4*L^2) :
    e*unit ≤ (z₀+667+up (Δ*unit) z₀)*n := by
  have ha := up_ge (a:=Δ*unit) hp
  by_cases hl : e ≤ L
  · rw [add_mul]
    have hh := Nat.mul_le_mul_right unit hl
    rw [mul_comm L] at hh
    omega
  have he' : 4*L*(e-L) ≤ D := by
    have h₁ : e-L+L=e := by omega
    nlinarith only [congrArg (fun x => 4*L*x) h₁,he]
  have hf : (e-L)*unit ≤ up (Δ*unit) z₀*n := by
    apply mul_cancel (show 0 < 4*z₀*n by positivity)
    nlinarith only [Nat.mul_le_mul_right (4*(e-L)*unit) hz,
      Nat.mul_le_mul_right (unit^2) he',Nat.mul_le_mul_right unit hu,
      Nat.mul_le_mul_right (4*n^2) ha]
  rw [add_mul]
  nlinarith only [hy,hf,congrArg (fun x => x*unit) (show e-L+L=e by omega)]

theorem sharp (hu : D*unit ≤ 4*Δ*n^2)
    (hz : z₀*n ≤ unit*L) (he : e < L) (hv : 4*L*e ≤ D+2*e^2)
    (hE : 4*Δ*unit+2*E^2 ≤ 4*z₀*E) :
    e*unit ≤ E*n := by
  by_contra! h
  have hb : E*n < unit*e := by rwa [mul_comm unit]
  have hi : unit*e < unit*L := Nat.mul_lt_mul_of_pos_left he (by decide)
  have hm : 4*(unit*L)*(E*n)+2*(unit*e)^2 < 4*(unit*L)*(unit*e)+2*(E*n)^2 := by
    zify at hi hb ⊢
    nlinarith only [mul_pos (sub_pos.mpr hb) (sub_pos.mpr
      (show (unit:ℤ)*e+(E:ℤ)*n < 2*(unit:ℤ)*L by linarith only [hi,hb]))]
  nlinarith only [hm,Nat.mul_le_mul_right (unit^2) hv,
    Nat.mul_le_mul_right unit hu,Nat.mul_le_mul_right (4*E*n) hz,
    Nat.mul_le_mul_right (n^2) hE]

def iterateRoot (u : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j+1, x => iterateRoot u j ((x+u/x)/2)

def alternate (Δ z : ℕ) : ℕ :=
  if 4*Δ*unit+z*z < 2*z*unit then
    if 2*Δ*unit < z*z then
      let u := z*z-2*Δ*unit
      let r := iterateRoot u 5 z
      let E := z-u/(r+1)
      if 4*Δ*unit+2*E*E ≤ 4*z*E then E else z+667+up (Δ*unit) z
    else z+667+up (Δ*unit) z
  else unit

def label (Δ z : ℕ) := min (labelRate Δ z) (alternate Δ z)

theorem alt_bound (h : Atlas n A a) (hn : 1500 ≤ n) (hz : z₀*n ≤ unit*L)
    (hl : 2*L ≤ n) (hu : deficit n A*unit ≤ 4*Δ*n^2) :
    (Holes.allowed n A L).card*unit ≤ alternate Δ z₀*n := by
  unfold alternate
  split
  next hp =>
    obtain ⟨y,hy,hy₁,hy₂⟩ := between hn hz
    have hpos : 0 < z₀ := by
      by_contra! h0
      rw [show z₀ = 0 by omega] at hp
      simp at hp
    have h₀ : 2*y ≤ n := by omega
    have hc := precise_threshold (by omega) hu hy₁ h₀ (by simpa only [sq] using hp)
    have he := h.edges h₀ hc
    have h₁ := coarse (by omega) hu hy₁ hy₂ hpos he.1
    have hs : Holes.allowed n A L ⊆ Holes.allowed n A y := by
      intro x hx
      obtain ⟨h₂,h₃⟩ := mem_allowed.mp hx
      exact mem_allowed.mpr ⟨h₂,hy.trans h₃⟩
    apply (Nat.mul_le_mul_right _ (card_le_card hs)).trans
    split
    next ht =>
      have hd : deficit n A < 2*y^2 := by
        apply Nat.lt_of_mul_lt_mul_right (a:=unit^2)
        nlinarith only [Nat.mul_le_mul_right unit hu,Nat.pow_le_pow_left hy₁ 2,
          Nat.mul_lt_mul_of_pos_right ht (show 0 < n^2 from Nat.pow_pos (by omega))]
      dsimp only
      split
      next he' =>
        exact sharp hu hy₁ (he.2 hd).1 (he.2 hd).2 (by simpa only [sq,mul_assoc] using he')
      exact h₁
    exact h₁
  rw [mul_comm unit n]
  exact Nat.mul_le_mul_right unit ((card_le_card (filter_subset ..)).trans_eq (card_board n))

theorem labels (h : Atlas n A a) (hn : 1500 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    (Holes.allowed n A ((k-2*s-3)*d)).card*unit ≤ label Δ (spanRate k s Q i)*n := by
  unfold label
  rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
  refine le_min (basic_labels h hn hq hi hu) ?_
  let L := min ((k-2*s-3)*d) (n/2)
  have hh : 2*L ≤ n := by have : L ≤ n/2 := min_le_right ..; omega
  have hz := span_lower (k:=k) (s:=s) hn hq hi
  have hs : Holes.allowed n A ((k-2*s-3)*d) ⊆ Holes.allowed n A L := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_allowed.mp hx
    exact mem_allowed.mpr ⟨hx,(min_le_left ..).trans hy⟩
  exact (Nat.mul_le_mul_right unit (card_le_card hs)).trans (alt_bound h hn hz hh hu)


end ShortBound.Probe

end
end Conjectures.Erdos272

