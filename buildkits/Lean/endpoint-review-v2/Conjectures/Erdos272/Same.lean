module

public import Conjectures.Erdos272.Parity

/-! The equal parity case and a common estimate for the cut at the centre. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}


theorem cut_loss (N b : ℚ) {L : ℚ} (hl : 0 ≤ L) :
    (gap N b)^2/2 - (gap (N-L) b)^2 ≤ 3/10*gap N b*L - (gap N b)^2/100 := by
  let u := gap N b
  let v := gap (N-L) b
  have hp : u ≤ v + L/2 := by
    have h1 : (N-L)/2-b ≤ v := le_max_left ..
    have h2 : 0 ≤ v := gap_nonneg ..
    exact max_le (by linarith) (by linarith)
  change u^2/2-v^2 ≤ 3/10*u*L-u^2/100
  rcases le_total u (L/2) with h|h
  · have hu : 0 ≤ u := gap_nonneg ..
    linarith only [sq_nonneg u,sq_nonneg v,mul_le_mul_of_nonneg_left h hu]
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr h) (show u-L/2 ≤ v by linarith only [hp]) 2
  linarith only [hh,sq_nonneg (7*u/10-L/2)]

theorem same_near {N b L R a E : ℚ} (hn : 0 ≤ N) (hl : 0 ≤ L) (hs : 2*N ≤ 5*b)
    (hb : L+2*b ≤ N) (ha : 0 ≤ a) (he : 0 ≤ E) (hm : a*(N-R) = L)
    (hr : R ≤ 16*N/25)
    (h : tri N b ≤ cap (N-L) b + a*(gap N b)^2 + (2/3)*(L*R) + (gap N b)^2/2 + 4*E) :
    L*N + (gap N b)^2 ≤ 10^6*E := by
  have hu : gap N b ≤ N/10 := max_le (by linarith) (by linarith)
  have hv := mul_le_mul_of_nonneg_right hu hl
  have ha' : a*(gap N b)^2 ≤ L*N/36 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gap_nonneg ..) hu 2) ha
    have h2 := mul_le_mul_of_nonneg_left hr (mul_nonneg ha hn)
    have h3 := congrArg (fun z => z*N) hm
    linarith only [h1,h2,h3]
  have ht := mul_le_mul_of_nonneg_left hb hl
  have hh := cut_loss N b hl
  have hR := mul_le_mul_of_nonneg_left hr hl
  unfold cap tri at h
  linarith only [h,hv,ha',ht,hh,hR,he,mul_nonneg hl hn,sq_nonneg (gap N b)]

theorem same_far {N b L R a E : ℚ} (_hn : 0 ≤ N) (hl : 0 ≤ L) (hs : 2*N ≤ 5*b)
    (hb : L+2*b ≤ N) (ha : a ≤ 1) (he : 0 ≤ E) (hr : 16*N/25 ≤ R)
    (h : tri N b ≤ tri (N-L) b - (R-b)^2/2 + a*(gap N b)^2 +
      (2/3)*(L*R) + (gap N b)^2/2 + 4*E) :
    L*N + (gap N b)^2 ≤ 10^6*E := by
  let u := N/2-b
  let r := R-N/2
  have hu : gap N b = u := max_eq_left (by linarith)
  rw [hu] at h ⊢
  have hl' : L ≤ 2*u := by unfold u; linarith
  have hu' : u ≤ N/10 := by unfold u; linarith
  have hr' : 7*u/5 ≤ r := by unfold r; linarith
  have hv := mul_le_mul_of_nonneg_left hr' (show 0 ≤ u by linarith)
  have h1 := mul_le_mul_of_nonneg_left hl' hl
  have h2 := mul_le_mul_of_nonneg_left (show L ≤ N/5 by linarith) hl
  have h3 := mul_le_mul_of_nonneg_right ha (sq_nonneg u)
  have h4 := sq_nonneg (r-2*L/3)
  unfold tri at h
  dsimp [r,u] at *
  linarith only [h,hv,h1,h2,h3,h4,he,mul_nonneg hl _hn,sq_nonneg (N/2-b)]

theorem Scene.same_parity (h : Scene F n t c p B) (hb : step B = 2)
    (hc : (c:ℤ) < lo B) : Narrow n c B := by
  have hw := h.room hc
  rw [hb,mul_comm] at hw
  have hh : (c:ℚ)+2*extent B ≤ n := by exact_mod_cast hw.le
  have h0 := h.base_long
  have h1 := h.size.err_single
  have h2 := noise_nonneg n
  unfold rect at h0
  rcases le_total ((n:ℚ)-p) (16*(n:ℚ)/25) with hr|hr
  · apply same_near (Nat.cast_nonneg n) (Nat.cast_nonneg c) h.long_bound hh h.weight.1 h2
      (by rw [sub_sub_cancel]; exact h.weight.2.2.1) hr
    linarith only [h0,h1,h.interval_cap hc,Nat.cast_nonneg (α:=ℚ) n]
  · have hk : (extent B:ℚ) ≤ (n:ℚ)-p := by
      linarith only [hr,hh,Nat.cast_nonneg (α:=ℚ) c,Nat.cast_nonneg (α:=ℚ) n]
    apply same_far (Nat.cast_nonneg n) (Nat.cast_nonneg c) h.long_bound hh h.weight.2.1 h2 hr
    linarith only [h0,h1,h.interval_cut hc hk,Nat.cast_nonneg (α:=ℚ) n]

theorem Scene.step_two (h : Scene F n t c p B) (hb : step B = 2) : Narrow n c B := by
  by_cases he : (byStep (rootedAP F c) 2).Nonempty
  · exact h.same_parity hb (h.parity hb he)
  exact h.opposite hb he

end
end Conjectures.Erdos272
