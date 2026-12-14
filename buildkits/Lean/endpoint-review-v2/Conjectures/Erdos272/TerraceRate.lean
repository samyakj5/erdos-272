module

public import Conjectures.Erdos272.TerraceFrame

/-! A certified palette size with the earlier one-interval extension as fallback. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Terrace
open Holes CloseRows
open scoped Classical
set_option maxHeartbeats 1500000
variable {n d e s k t p q i j N M Δ H u α β r x y z w : ℕ} {a : ℤ}
    {A F G : Family} {I J K S T Z V U P Q : Block}
    {f g : Block → ℕ} {b c : ℕ → ℕ}

variable {v m : ℕ}

def shade (N r Δ α β u : ℕ) : ℕ :=
  let v := (u-α)*708/1000+3334
  if β+v≤u ∧ 4*Δ*unit+α^2 < 2*(v-3334)^2+2*unit*α ∧
      (2*v+β)*N+2*r*unit ≤ unit*N then β+v else u

theorem small (hn : 300 ≤ n) (la : α*n ≤ e*unit) (he : e+w = n+1)
    (hu : (n+1)^2*unit ≤ 4*m*unit+4*Δ*n^2)
    (ht : t=v*n/unit)
    (hr : 4*Δ*unit+α^2 < 2*(v-3334)^2+2*unit*α) : w^2 < 2*t^2+4*m := by
  have h₁ : (v-3334)*n ≤ t*unit := by
    have hh : v*n < (t+1)*unit := (Nat.div_lt_iff_lt_mul unit_pos).mp (by omega)
    rw [Nat.sub_mul]
    unfold unit at *
    omega
  have h₂ : w^2*unit^2+2*unit*α*n^2 ≤ (n+1)^2*unit^2+α^2*n^2 := by
    have ho : w*unit+α*n ≤ (n+1)*unit := by
      rw [← he,add_mul]
      omega
    have hit := Nat.zero_le (w*unit)
    zify at ho he la hit ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr ho)
      (show 0 ≤ ((n:ℤ)+1)*unit+w*unit-α*n by omega),show 0 ≤ (α:ℤ)*unit*n by positivity]
  apply Nat.lt_of_mul_lt_mul_right (a:=unit^2)
  nlinarith only [h₂,Nat.mul_lt_mul_of_pos_right hr (by positivity : 0 < n^2),
    Nat.mul_le_mul_right unit hu,Nat.pow_le_pow_left h₁ 2]

theorem one (h : Atlas n A a) (hN : 300 ≤ N) (hn : N ≤ n) (hb : Pine.Band n A α β)
    (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hr : 4*Δ*unit+α^2 < 2*(v-3334)^2+2*unit*α)
    (hw : (2*v+β)*N+2*r*unit ≤ unit*N) : Frame n A r (β+v) := by
  let t := v*n/unit
  let e := (exterior n A).card
  let w := (region A).card+1
  have hh : e+w=n+1 := by dsimp [e,w]; have := h.cut; omega
  have h₁ : 2*v+β ≤ unit := Nat.le_of_mul_le_mul_right
    (le_trans (Nat.le_add_right ..) hw) (by omega)
  have h₂ : (2*v+β)*n+2*r*unit ≤ unit*n := by
    have hh := Nat.mul_le_mul_right (n-N) h₁
    rw [Nat.mul_sub,Nat.mul_sub] at hh
    have := Nat.mul_le_mul_left (2*v+β) hn
    have := Nat.mul_le_mul_left unit hn
    omega
  have h₃ : t*unit ≤ v*n := Nat.div_mul_le_self ..
  have h₄ : e*unit ≤ β*n := hb.high
  have h₅ : 2*t+2*r < w := by
    have h₆ : (2*t+2*r+e)*unit ≤ n*unit := by
      nlinarith only [h₂,h₃,h₄]
    have := Nat.le_of_mul_le_mul_right h₆ unit_pos
    omega
  have h₆ : w^2 < 2*t^2+4*A.card := small (hN.trans hn) hb.low hh
    (by rw [← h.eq,add_mul]; omega) rfl hr
  have ha : A.Nonempty := card_pos.mp (by
    by_contra! h
    nlinarith only [h,h₆,Nat.pow_le_pow_left (show 2*t ≤ w by omega) 2,Nat.zero_le (t^2)])
  exact frame h ha hh.symm h₅ h₆ (by rw [add_mul,add_mul]; exact Nat.add_le_add h₄ h₃)


theorem palette_frame (h : Atlas n A a) (hN : 300 ≤ N) (hn : N ≤ n) (hb : Pine.Band n A α β)
    (hu : deficit n A*unit ≤ 4*Δ*n^2) (hc : Atoll.Valid Δ α β u)
    (ho : Atoll.suitable N u s d) :
    Frame n A ((s+1)*d) (shade N ((s+1)*d) Δ α β u) := by
  unfold shade
  dsimp only
  split
  next he => exact one h hN hn hb hu he.2.1 he.2.2
  obtain ⟨r,hrd,hr,I,hI,J,hJ,hlo,hhi⟩ := Atoll.gap h hN hn hu hb hc ho
  have hw₁ := (h.line hI).width
  have hw₂ := (h.line hJ).width
  let W := I ∪ (board n \ J)
  have hv : W.card+2*r ≤ n := by
    have h₀ := card_union_le I (board n \ J)
    have hh := card_sdiff_add_card_eq_card (h.inside hJ)
    rw [card_board] at hh
    unfold W
    omega
  refine ⟨I,hI,W,?_,subset_union_left,?_⟩
  · nlinarith only [hr,Nat.mul_le_mul_right unit hv]
  intro z hz hh
  have hz' : z ∈ J := by by_contra hg; exact hh (mem_union_right _ (mem_sdiff.mpr ⟨hz,hg⟩))
  exact ⟨J,hJ,hz',by omega,by omega⟩

end ShortBound.Terrace
end
end Conjectures.Erdos272
