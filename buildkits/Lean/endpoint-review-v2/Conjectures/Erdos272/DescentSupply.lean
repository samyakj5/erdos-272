module

public import Conjectures.Erdos272.MillDominantSupply

/-! Bounding the mixed-step price using the length of its own progression grid. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ReserveGrid
variable {d m n : ℕ} {M A R X : Block}

def descentRate (d : ℕ) :=
  if d = 1 then 30 else if d = 2 then 24 else if d = 3 then 22 else if d ≤ 5 then 20 else 18

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem massFloor_short :
    massFloor 1249 ≤ 282000 ∧ massFloor 749 ≤ 265000 ∧
    massFloor 499 ≤ 252000 ∧ massFloor 374 ≤ 242000 ∧
    massFloor 249 ≤ 228000 := by decide +kernel

theorem mass_from_floor {p b : ℕ} (hm : m ≤ p) (hb : massFloor p ≤ b) :
    mass m ≤ b/100000 := by
  have h1 : mass m ≤ mass p := SieveEstimate.mono (s := sieve m) (t := sieve p)
    (fun _ h => mem_sieve.mpr ⟨(mem_sieve.mp h).1.trans hm,(mem_sieve.mp h).2⟩)
  have h2 : (massFloor p : ℚ) ≤ b := by exact_mod_cast hb
  linarith only [h1,h2,massFloor_bound p]

theorem descent_arithmetic {s z C P : ℚ} (hn : 1000 ≤ n) (hu : n ≤ 1499)
    (hd : 1 ≤ d) (hm : m*d ≤ n) (hs : 0 ≤ s) (hz : s^2 ≤ 2*z)
    (hc : C ≤ z/4+3/2*s+9/4)
    (hp : 27/100*z + s^2/144 - (11/12+3/2*mass m)*s - 5/4*(sieve m).card ≤ P) :
    21*C ≤ 20*P+(descentRate d*n : ℕ) := by
  have hcount : 3*((sieve m).card:ℚ) ≤ (m:ℚ)+9 := by exact_mod_cast sieve_count m
  have hn' : 1000 ≤ (n:ℚ) := by exact_mod_cast hn
  obtain ⟨h1,h2,h3,h4,h6⟩ := massFloor_short
  have cheap {L : ℚ} (hb : mass m ≤ L)
      (hf : 90/77*(299/6+30*L)^2 + 25/3*((m:ℚ)+9) + 189/4 ≤ (descentRate d*n : ℕ)) :
      21*C ≤ 20*P+(descentRate d*n : ℕ) := by
    have ht := mul_le_mul_of_nonneg_right hb hs
    have hw := sq_nonneg (77/180*s-(299/6+30*L))
    linarith only [ht,hw,hz,hc,hp,hcount,hf]
  by_cases he : d = 1
  · subst d
    rw [Nat.mul_one] at hm
    have hm' : (m:ℚ) ≤ n := by exact_mod_cast hm
    by_cases h : n ≤ 1249
    · apply cheap (mass_from_floor (hm.trans h) h1)
      norm_num [descentRate]
      linarith only [hm',hn']
    have ht : (1250:ℚ) ≤ n := by exact_mod_cast (show 1250 ≤ n by omega)
    apply cheap (mass1500 (show m ≤ 2199 by omega))
    norm_num [descentRate]
    linarith only [hm',ht]
  by_cases he' : d = 2
  · subst d
    have hm' : (m:ℚ)*2 ≤ n := by exact_mod_cast hm
    apply cheap (mass_from_floor (show m ≤ 749 by omega) h2)
    norm_num [descentRate]
    linarith only [hm',hn']
  by_cases he'' : d = 3
  · subst d
    have hm' : (m:ℚ)*3 ≤ n := by exact_mod_cast hm
    apply cheap (mass_from_floor (show m ≤ 499 by omega) h3)
    norm_num [descentRate]
    linarith only [hm',hn']
  by_cases he5 : d ≤ 5
  · have h4m := (Nat.mul_le_mul_left m (show 4 ≤ d by omega)).trans hm
    have hm' : (m:ℚ)*4 ≤ n := by exact_mod_cast h4m
    apply cheap (mass_from_floor (show m ≤ 374 by omega) h4)
    norm_num [descentRate,he,he',he'',he5]
    linarith only [hm',hn']
  have h6m := (Nat.mul_le_mul_left m (show 6 ≤ d by omega)).trans hm
  have hm' : (m:ℚ)*6 ≤ n := by exact_mod_cast h6m
  apply cheap (mass_from_floor (show m ≤ 249 by omega) h6)
  norm_num [descentRate,he,he',he'',he5]
  linarith only [hm',hn']

theorem descent_supply (hn : 1000 ≤ n) (hu : n ≤ 1499)
    (hd : 1 ≤ d) (hm : m*d ≤ n) (hm3 : 3 ≤ m)
    (h6 : DenseSix M) (h6' : DenseSix X)
    (hM : Thin m M) (hA : Thin m A) (hR : Thin m R) (hX : Thin m X)
    (hs : X ⊆ R) (l w : ℕ) (h1 : l+A.card+w ≤ M.card) (h2 : R.card ≤ w+X.card) :
    21*((l+1)*w+(A.card+1)*(R.card+1)) ≤ 20*supply M A R X + descentRate d*n := by
  have hb := card_le_card hs
  have hd' := rebate_supply hm3 h6 h6' hM hA hR hX hs (by omega)
  have h1' : (l:ℚ)+A.card+w ≤ M.card := by exact_mod_cast h1
  have h2' : (R.card:ℚ) ≤ (w:ℚ)+X.card := by exact_mod_cast h2
  have hb' : (X.card:ℚ) ≤ R.card := by exact_mod_cast hb
  have hc := volume1500 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hb' h2' h1'
  have hz := volume_lower (s := (M.card:ℚ)) (a := (A.card:ℚ)) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hb'
  have hp : (0:ℚ) ≤ M.card+X.card := by positivity
  exact_mod_cast descent_arithmetic hn hu hd hm hp hz hc hd'

end ReserveGrid

end
end Conjectures.Erdos272
