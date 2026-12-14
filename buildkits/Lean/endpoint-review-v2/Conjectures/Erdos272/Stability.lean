module

public import Conjectures.Erdos272.Net

/-! With a genuinely short avoider, the common point of the small members is close to an end. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}


theorem high_profit_impossible {N b L R E : ℚ} (hn : 0 < N) (hl : 0 ≤ L)
    (hs : 2*N ≤ 5*b) (hb : L+b ≤ N) (hr : L+R ≤ N) (he : E = N^2/10^35)
    (h : tri N b ≤ 5/3*(L*R-27/50*b*(N-b/2)) + cap (N-L) b +
      (gap N b)^2/2 + 4*E) : False := by
  have hv := pow_le_pow_left₀ (gap_nonneg N b)
    (show gap N b ≤ N/10 from max_le (by linarith) (by linarith)) 2
  have h1 := pow_le_pow_left₀ (show 0 ≤ N-L-b by linarith)
    (show N-L-b ≤ 3*N/5-L by linarith) 2
  have h2 := mul_le_mul_of_nonneg_left hr hl
  unfold cap tri at h
  linarith only [h,hv,h1,h2,he,sq_nonneg (gap (N-L) b),sq_nonneg (N-b),
    sq_pos_of_pos hn,sq_nonneg (35*L-16*N)]

theorem low_profit_end {N b L E : ℚ} (hl : 0 ≤ L)
    (hs : 2*N ≤ 5*b) (hb : L+b ≤ N) (hgap : 250*b ≤ 249*N) (he : 0 ≤ E)
    (h : tri N b ≤ 5/3*(L^2/5) + cap (N-L) b + (gap N b)^2/2 + 4*E) :
    L*N + (gap N b)^2 ≤ 10^6*E := by
  have hu : gap N b ≤ (N-b)/6 := max_le (by linarith only [hs]) (by linarith only [hb,hl])
  have h1 := mul_le_mul_of_nonneg_right hu hl
  have h2 := mul_le_mul_of_nonneg_left hb hl
  have h3 := mul_le_mul_of_nonneg_left hgap hl
  unfold cap tri at h
  linarith only [h,h1,h2,h3,he,cut_loss N b hl,sq_nonneg (gap N b)]

theorem Scene.step_one (h : Scene F n t c p B) (hb : step B = 1)
    (hgap : 250*extent B ≤ 249*n) : Narrow n c B := by
  have h0 := h.net_bound hb
  have h1 : (c:ℚ)+extent B ≤ n := by
    have hh := h.room (h.on_right hb)
    rw [hb,mul_one] at hh
    exact_mod_cast hh.le
  have h2 : (c:ℚ)+((n:ℚ)-p) ≤ n := by
    have he : (c:ℚ) ≤ p := by exact_mod_cast h.cut
    linarith only [he]
  unfold maximumProfit profit at h0
  rcases le_total ((c:ℚ)*((n:ℚ)-p)-27/50*extent B*((n:ℚ)-extent B/2))
    ((c:ℚ)^2/5) with h3|h3
  · rw [max_eq_left h3] at h0
    exact low_profit_end (Nat.cast_nonneg c) h.long_bound h1 (by exact_mod_cast hgap)
      (noise_nonneg n) h0
  · rw [max_eq_right h3] at h0
    exact (high_profit_impossible h.size.ratpos (Nat.cast_nonneg c) h.long_bound h1 h2 rfl h0).elim

theorem Scene.stability (h : Scene F n t c p B) (hgap : 250*extent B ≤ 249*n) :
    Narrow n c B := by
  rcases h.step_cases with hb|hb
  · exact h.step_one hb hgap
  exact h.step_two hb

end
end Conjectures.Erdos272
