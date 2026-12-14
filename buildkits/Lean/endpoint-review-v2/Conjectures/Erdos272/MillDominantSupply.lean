module

public import Conjectures.Erdos272.MillDominantMass

/-! Shift each rectangle count before applying the volume inequality. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d n : ℕ}

variable {M A R X : Block}

theorem volume1500 {s l w a b t : ℚ} (hl : 0 ≤ l) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hb : t ≤ b) (hj : b ≤ w+t) (hs : l+a+w ≤ s) :
    (l+1)*w+(a+1)*(b+1) ≤ volume s a b t/4 + 3/2*(s+t) + 9/4 := by
  have h1 := volume_base (l:=l+1) (a:=a+1) (j:=b+1-t) (w:=w+1)
    (by linarith) (by linarith) ht (by linarith) (by linarith)
  rw [sub_add_cancel] at h1
  have h2 := pow_le_pow_left₀ (show 0 ≤ l+1+(a+1)+(w+1) by linarith)
    (show l+1+(a+1)+(w+1) ≤ s+3 by linarith) 2
  unfold volume at *
  linarith only [h1,h2,hl,ht]

theorem arithmetic1500 {n m H s Z P C : ℚ} (hn : 1500 ≤ n)
    (hm : 3*m ≤ n+9) (hH : H ≤ 301/100) (hs : 0 ≤ s) (hz : s^2 ≤ 2*Z)
    (hc : C ≤ Z/4+3/2*s+9/4)
    (hp : 27/100*Z + s^2/144 - (11/12+3/2*H)*s - 5/4*m ≤ P) :
    21*C ≤ 20*P+24*n := by
  have ht := mul_le_mul_of_nonneg_right hH hs
  have hu := sq_nonneg (77/180*s-2102/15)
  linarith only [ht,hu,hz,hc,hp,hm,hn]

theorem supply1500 (hn : 1500 ≤ n) (hl : n ≤ 2199)
    (h6 : DenseSix M) (h6' : DenseSix X)
    (hM : Thin n M) (hA : Thin n A) (hR : Thin n R) (hX : Thin n X)
    (hs : X ⊆ R) (l w : ℕ) (h1 : l+A.card+w ≤ M.card) (h2 : R.card ≤ w+X.card) :
    21*((l+1)*w+(A.card+1)*(R.card+1)) ≤ 20*supply M A R X + 24*n := by
  have hb := card_le_card hs
  have hd := rebate_supply (by omega) h6 h6' hM hA hR hX hs (by omega)
  have h1' : (l:ℚ)+A.card+w ≤ M.card := by exact_mod_cast h1
  have h2' : (R.card:ℚ) ≤ (w:ℚ)+X.card := by exact_mod_cast h2
  have hb' : (X.card:ℚ) ≤ R.card := by exact_mod_cast hb
  have hm : 3*((sieve n).card:ℚ) ≤ (n:ℚ)+9 := by exact_mod_cast sieve_count n
  have hn' : 1500 ≤ (n:ℚ) := by exact_mod_cast hn
  have hc := volume1500 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hb' h2' h1'
  have hz := volume_lower (s := (M.card:ℚ)) (a := (A.card:ℚ)) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hb'
  have hH := mass1500 hl
  have hp : (0:ℚ) ≤ M.card+X.card := by positivity
  exact_mod_cast arithmetic1500 hn' hm hH hp hz hc hd


end ReserveGrid


end
end Conjectures.Erdos272
