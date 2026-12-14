module

public import Conjectures.Erdos272.ReserveGridDensity

/-! Combining the three pair counts in one aligned step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n : ℕ} {M A R X : Block}

def volume (s a b t : ℚ) : ℚ := s^2 + 2*(a+b-t)*t + t^2

def supply (M A R X : Block) : ℕ :=
  (sift (pairs M)).card + (sift (A ×ˢ X)).card + (sift (touching R X)).card

theorem supply_density (hM : Thin n M) (hA : Thin n A) (hR : Thin n R) (hX : Thin n X)
    (hs : X ⊆ R) (ha : A.card + R.card ≤ M.card + X.card) :
    27/100 * volume M.card A.card R.card X.card -
      (1/2+3/2*mass n)*((M.card:ℚ)+X.card) -
      5/4*(sieve n).card ≤ (supply M A R X:ℚ) := by
  have h1 := all_density hM
  have h2 := product_density hA hX
  have h3 := touch_density hR hX hs
  have h4 : (A.card:ℚ)+R.card ≤ (M.card:ℚ)+X.card := by exact_mod_cast ha
  have h5 := mul_le_mul_of_nonneg_right h4 (mass_nonneg n)
  unfold volume supply area at *
  rw [Nat.cast_add,Nat.cast_add]
  linarith only [h1,h2,h3,h5]

theorem volume_lower {s a b t : ℚ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hb : t ≤ b) :
    (s+t)^2 ≤ 2*volume s a b t := by
  have h1 := mul_nonneg (show 0 ≤ a+b-t by linarith) ht
  unfold volume
  linarith only [h1,sq_nonneg (s-t)]

theorem volume_base {l w a j t : ℚ} (hl : 0 ≤ l) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hj0 : 0 ≤ j) (hj : j ≤ w) :
    4*(l*w+a*(j+t)) ≤ volume (l+a+w) a (j+t) t := by
  unfold volume
  have h1 := mul_nonneg ha (sub_nonneg.mpr hj)
  rcases le_total a j with h|h
  · have h2 := mul_nonneg (sub_nonneg.mpr h) ht
    linarith only [h1,h2,sq_nonneg (l+a-w),sq_nonneg t]
  have h2 : (a-j)^2 ≤ (l+a-w)^2 + 4*a*(w-j) := by
    rcases le_total w a with h'|h'
    · have h3 := mul_nonneg hl (sub_nonneg.mpr h')
      have h4 := mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ 2*a+j+w by linarith)
      linarith only [h3,h4,sq_nonneg l]
    · have h3 := mul_nonneg ha (sub_nonneg.mpr h')
      have h4 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3*a+j by linarith)
      linarith only [h3,h4,sq_nonneg (l+a-w)]
  linarith only [h2,sq_nonneg (t+j-a)]

theorem volume_upper {s l w a b t : ℚ} (hl : 0 ≤ l) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hb : t ≤ b) (hj : b ≤ w+t) (hs : l+a+w ≤ s) :
    (l+1)*w+(a+1)*(b+1) ≤ volume s a b t/4 + 2*(s+t) + 1 := by
  have h1 := volume_base hl ha ht (sub_nonneg.mpr hb) (show b-t ≤ w by linarith)
  rw [sub_add_cancel] at h1
  have h2 := pow_le_pow_left₀ (show 0 ≤ l+a+w by linarith) hs 2
  unfold volume at *
  linarith only [h1,h2,hl,ha,ht,hj,hs]

theorem local_arithmetic {n m H s Z P C : ℚ} (hn : 5000 ≤ n)
    (hm : 3*m ≤ n+9) (hH : 200*H^2 ≤ n) (hz : s^2 ≤ 2*Z)
    (hc : C ≤ Z/4+2*s+1) (hp : 27/100*Z - (1/2+3/2*H)*s - 5/4*m ≤ P) :
    21*C ≤ 20*P+36*n := by
  have hu : (26/10+3/2*H)^2 ≤ 10201/500000*n := by
    linarith only [hH,hn,sq_nonneg (H-5)]
  have hs := sq_nonneg (3/400*s-(26/10+3/2*H))
  linarith only [hu,hs,hz,hc,hp,hm,hn]

theorem supply_count (hn : 5000 ≤ n) (hH : 200*(mass n)^2 ≤ (n:ℚ))
    (hM : Thin n M) (hA : Thin n A) (hR : Thin n R) (hX : Thin n X)
    (hs : X ⊆ R) (l w : ℕ) (h1 : l+A.card+w ≤ M.card) (h2 : R.card ≤ w+X.card) :
    21*((l+1)*w+(A.card+1)*(R.card+1)) ≤ 20*supply M A R X + 36*n := by
  have hb := card_le_card hs
  have hd := supply_density hM hA hR hX hs (by omega)
  have h1' : (l:ℚ)+A.card+w ≤ M.card := by exact_mod_cast h1
  have h2' : (R.card:ℚ) ≤ (w:ℚ)+X.card := by exact_mod_cast h2
  have hb' : (X.card:ℚ) ≤ R.card := by exact_mod_cast hb
  have hm : 3*((sieve n).card:ℚ) ≤ (n:ℚ)+9 := by exact_mod_cast sieve_count n
  have hn' : 5000 ≤ (n:ℚ) := by exact_mod_cast hn
  have hc := volume_upper (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hb' h2' h1'
  have hz := volume_lower (s := (M.card:ℚ)) (a := (A.card:ℚ)) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hb'
  exact_mod_cast local_arithmetic hn' hm hH hz hc hd

end ReserveGrid

end
end Conjectures.Erdos272
