module

public import Conjectures.Erdos272.ReduceDominantSieve
public import Conjectures.Erdos272.ReserveGridMixed

/-! Using simultaneous divisibility to reduce the cost of every mixed step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d n : ℕ}

variable {M A R X : Block}

theorem rebate_supply (hn : 3 ≤ n) (h6 : DenseSix M) (h6' : DenseSix X) (hM : Thin n M) (hA : Thin n A) (hR : Thin n R) (hX : Thin n X)
    (hs : X ⊆ R) (ha : A.card + R.card ≤ M.card + X.card) :
    27/100 * volume M.card A.card R.card X.card +
      ((M.card:ℚ)+X.card)^2/144 -
      (11/12+3/2*mass n)*((M.card:ℚ)+X.card) -
      5/4*(sieve n).card ≤ (supply M A R X:ℚ) := by
  have h1 := rebate_all hn h6 hM
  have h2 := product_density hA hX
  have h3 := rebate_touch hn h6' hR hX hs
  have h4 : (A.card:ℚ)+R.card ≤ (M.card:ℚ)+X.card := by exact_mod_cast ha
  have h5 := mul_le_mul_of_nonneg_right h4 (mass_nonneg n)
  unfold volume supply area at *
  rw [Nat.cast_add,Nat.cast_add]
  linarith only [h1,h2,h3,h5,sq_nonneg ((M.card:ℚ)-X.card)]

theorem rebate_arithmetic {n m H s Z P C : ℚ} (hn : 2200 ≤ n)
    (hm : 3*m ≤ n+9) (hH : H ≤ 5) (hs : 0 ≤ s) (hz : s^2 ≤ 2*Z)
    (hc : C ≤ Z/4+2*s+1)
    (hp : 27/100*Z + s^2/144 - (11/12+3/2*H)*s - 5/4*m ≤ P) :
    21*C ≤ 20*P+36*n := by
  have ht := mul_le_mul_of_nonneg_right hH hs
  have hu := sq_nonneg (77/180*s-631/3)
  linarith only [ht,hu,hz,hc,hp,hm,hn]

theorem rebate_count (hn : 2200 ≤ n) (hl : n ≤ 5000)
    (h6 : DenseSix M) (h6' : DenseSix X)
    (hM : Thin n M) (hA : Thin n A) (hR : Thin n R) (hX : Thin n X)
    (hs : X ⊆ R) (l w : ℕ) (h1 : l+A.card+w ≤ M.card) (h2 : R.card ≤ w+X.card) :
    21*((l+1)*w+(A.card+1)*(R.card+1)) ≤ 20*supply M A R X + 36*n := by
  have hb := card_le_card hs
  have hd := rebate_supply (by omega) h6 h6' hM hA hR hX hs (by omega)
  have h1' : (l:ℚ)+A.card+w ≤ M.card := by exact_mod_cast h1
  have h2' : (R.card:ℚ) ≤ (w:ℚ)+X.card := by exact_mod_cast h2
  have hb' : (X.card:ℚ) ≤ R.card := by exact_mod_cast hb
  have hm : 3*((sieve n).card:ℚ) ≤ (n:ℚ)+9 := by exact_mod_cast sieve_count n
  have hn' : 2200 ≤ (n:ℚ) := by exact_mod_cast hn
  have hc := volume_upper (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hb' h2' h1'
  have hz := volume_lower (s := (M.card:ℚ)) (a := (A.card:ℚ)) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hb'
  have hH : mass n ≤ 5 := SieveEstimate.mono (s := sieve n) (t := sieve 5000)
    (fun d hd => mem_sieve.mpr ⟨(mem_sieve.mp hd).1.trans hl,(mem_sieve.mp hd).2⟩)
    |>.trans SieveEstimate.start
  have hp : (0:ℚ) ≤ M.card+X.card := by positivity
  exact_mod_cast rebate_arithmetic hn' hm hH hp hz hc hd

end ReserveGrid


end
end Conjectures.Erdos272
