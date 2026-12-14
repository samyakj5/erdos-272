module

public import Conjectures.Erdos272.StepOne

/-! A shortest avoiding progression must have extent greater than two fifths of the ground interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}


theorem Scene.rect_max (h : Scene F n t c p B) :
    rect n c p ≤ lam c p*(n:ℚ)^2/4 := by
  unfold rect
  have hh := mul_nonneg h.weight.1 (sq_nonneg ((n:ℚ)-2*p))
  rw [← h.weight.2.2.1]
  linarith only [hh]

theorem Scene.lam_min (h : Scene F n t c p B) :
    (c:ℚ)*n ≤ lam c p*(n:ℚ)^2 := by
  have hp : (p:ℚ) ≤ n := by exact_mod_cast h.top
  have he := mul_le_mul_of_nonneg_left hp h.weight.1
  rw [h.weight.2.2.1] at he
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)

theorem Scene.rect_le (_h : Scene F n t c p B) :
    rect n c p ≤ (c:ℚ)*n :=
  mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem Scene.interval_weight' (h : Scene F n t c p B) :
    ((intervals F c).card:ℚ) ≤ (1-lam c p)*cap n (extent B) + noise n := by
  linarith only [h.interval_weight,h.size.err_single,Nat.cast_nonneg (α:=ℚ) n]

theorem short_contradiction {N b a R E : ℚ} (hn : 0 < N) (hb : 0 ≤ b) (hs : 5*b ≤ 2*N)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : R ≤ a*N^2/4) (he : E = N^2/10^35)
    (h : tri N b ≤ (1-a)*cap N b + a*(gap N b)^2 + 2/3*R +
      (1-a)*(21/25)*(gap N b)^2 + 4*E) : False := by
  have hg : gap N b = N/2-b := max_eq_left (by linarith)
  have h1 : tri N b - (gap N b)^2 - N^2/6 ≥ N^2/300 := by
    rw [hg]
    have hh := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2*N+5*b by linarith)
    unfold tri
    linarith only [hh]
  have h2 : N^2/100 ≤ (gap N b)^2 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ N/10 by linarith)
      (show N/10 ≤ gap N b by rw [hg]; linarith) 2
    linarith only [hh]
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha')
  unfold cap at h
  linarith only [hr,h,he,h3,h4,sq_pos_of_pos hn,mul_nonneg ha (sq_nonneg N)]

theorem Scene.is_long (h : Scene F n t c p B) : Long n B := by
  unfold Long
  by_contra! he
  have hs : 5*(extent B:ℚ) ≤ 2*n := by exact_mod_cast he.le
  apply short_contradiction h.size.ratpos (Nat.cast_nonneg _) hs h.weight.1 h.weight.2.1
    h.rect_max (show noise n = _ from rfl)
  linarith only [h.interval_weight',h.primary,h.after_one]

theorem Scene.long_bound (h : Scene F n t c p B) :
    2*(n:ℚ) ≤ 5*extent B := by exact_mod_cast (show 2*n ≤ 5*extent B from h.is_long)

theorem Scene.step_cases (h : Scene F n t c p B) : step B = 1 ∨ step B = 2 := by
  have hp := h.line.pos
  have hw := h.span
  have hl : 2*n ≤ 5*extent B := h.is_long
  by_contra! hn
  have := Nat.mul_le_mul_left (extent B) (show 3 ≤ step B by omega)
  omega

theorem Scene.base_long (h : Scene F n t c p B) :
    tri n (extent B) ≤ ((intervals F c).card:ℚ) + lam c p*(gap n (extent B))^2 +
      (2/3)*rect n c p + (gap n (extent B))^2/2 + 3*noise n := by
  linarith only [h.primary,h.after_one_long h.is_long]

def Narrow (n c : ℕ) (B : Block) : Prop :=
  (c:ℚ)*n + (gap n (extent B))^2 ≤ 10^6*noise n

end
end Conjectures.Erdos272
