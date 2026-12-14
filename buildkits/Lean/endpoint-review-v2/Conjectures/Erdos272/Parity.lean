module

public import Conjectures.Erdos272.Short

/-! Stability when the shortest avoiding progression is on the opposite parity class. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}


theorem Scene.parity (h : Scene F n t c p B) (hb : step B = 2)
    (hne : (byStep (rootedAP F c) 2).Nonempty) : (c:ℤ) < lo B := by
  obtain ⟨S,hs⟩ := hne
  obtain ⟨hs,h2⟩ := mem_byStep.mp hs
  obtain ⟨hr,hc⟩ := mem_through.mp hs
  have ht := (mem_regular.mp hr).2.1.line
  obtain ⟨x,hx,hx'⟩ := h.good.hits (regular_sub _ h.reg) (regular_sub _ hr) h.line.ne
  have h1 := h.line.divides (lo_mem h.line.ne) hx
  have h3 := ht.divides hx' hc
  rw [h2,← hb] at h3
  exact h.right_of h.member (by simpa using dvd_add h1 h3)

theorem Scene.parity_saving (h : Scene F n t c p B)
    (he : ¬ (byStep (rootedAP F c) 2).Nonempty) :
    suffix (regular F) n 2 ≤ (gap n (extent B))^2/2 + (5/12)*rect n c p + 2*noise n := by
  have hh := beam_split F c 2
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,zero_add] at hh
  rw [suffix_step _ (show 2 ≤ n by have := h.size.huge; omega)]
  unfold beam at hh
  rw [hh]
  linarith only [h.two_cost,h.after_two h.is_long]

theorem opposite_estimate {N b a R E : ℚ} (hn : 0 ≤ N) (hb : 2*b ≤ N)
    (hs : 2*N ≤ 5*b) (ha : 0 ≤ a) (hr : R ≤ a*N^2/4) (he : 0 ≤ E)
    (h : tri N b ≤ (1-a)*cap N b + a*(gap N b)^2 + (gap N b)^2/2 + 5/12*R + 5*E) :
    a*N^2 + (gap N b)^2 ≤ 10^6*E := by
  have hg : gap N b = N/2-b := max_eq_left (by linarith)
  have h1 : N^2/8 ≤ tri N b := by
    have hh := pow_le_pow_left₀ (show 0 ≤ N/2 by linarith)
      (show N/2 ≤ N-b by linarith) 2
    unfold tri; linarith only [hh]
  have h2 : (gap N b)^2 ≤ N^2/100 := by
    have hh := pow_le_pow_left₀ (gap_nonneg N b)
      (show gap N b ≤ N/10 by rw [hg]; linarith) 2
    linarith only [hh]
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 ha
  unfold cap at h
  linarith only [h,h3,h4,hr,he,sq_nonneg (gap N b)]

theorem Scene.opposite (h : Scene F n t c p B) (hb : step B = 2)
    (he : ¬ (byStep (rootedAP F c) 2).Nonempty) : Narrow n c B := by
  have hl := h.span
  rw [hb,mul_comm] at hl
  have hu := opposite_estimate (N := n) (b := extent B) (Nat.cast_nonneg _)
    (by exact_mod_cast hl.le) h.long_bound h.weight.1 h.rect_max (noise_nonneg n)
    (by linarith only [h.primary,h.parity_saving he,h.interval_weight'])
  exact (add_le_add h.lam_min le_rfl).trans hu

end
end Conjectures.Erdos272
