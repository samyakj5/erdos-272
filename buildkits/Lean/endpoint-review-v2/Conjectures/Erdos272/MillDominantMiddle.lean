module

public import Conjectures.Erdos272.MillDominantHoles
public import Conjectures.Erdos272.MillDominantRows

/-! The intermediate witness range using the improved triple estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
open Holes ShortBound
namespace WorstPoint

variable {n h : ℕ} {A G F : Family} {B : Block} {a c : ℤ}

theorem middle_low (l : Data n h A G a) (hn : 1500 ≤ n) (hs : n < 25*h) :
    1840*G.card ≤ 460*deficit n A + 64*n^2 := by
  have hc := counted1500 l hn (by omega)
  have he := l.atlas.sharp_total (by omega)
  have ht : 23*n ≤ 10*(h*(h-2)) := by
    have ht := Nat.mul_le_mul_left h (show 58 ≤ h-2 by omega)
    omega
  have hu : 10000*(180*n^2/10000) ≤ 180*n^2 := Nat.mul_div_le _ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  linarith only [hc,he,Nat.mul_le_mul_right G.card ht,Nat.mul_le_mul_left n hu,
    Nat.zero_le (n^3)]

theorem middle_high (l : Data n h A G a) (hn : 1500 ≤ n) (hs : n < 20*h) :
    14000*G.card ≤ 3000*deficit n A + 72*n^2 := by
  have hc := (estimates1500 l hn (by omega)).1
  have ht : 7*n ≤ 2*(h*(h-2)) := by
    have ht := Nat.mul_le_mul_left h (show 70 ≤ h-2 by omega)
    omega
  have hu : 10000*(180*n^2/10000) ≤ 180*n^2 := Nat.mul_div_le _ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  linarith only [hc,Nat.mul_le_mul_right G.card ht,Nat.mul_le_mul_left n hu]

theorem Witness.middle_given (w : Witness F n c B) (hn : 1500 ≤ n)
    (hr : 4000*(regular F).card + 1000*deficit n (ordinary F) ≤ 1656*n^2)
    (hs : n < 25*B.card) (hh : 25*B.card ≤ 2*n) : F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := w.data
  have hd := w.divide
  have ht := w.tiny_large (by omega)
  have hw := w.rooted_bound
  have he := sq_base n
  have h₂ := Nat.mul_le_mul_right n hh
  have h₃ := Nat.mul_le_mul_right n hn
  rw [← sq] at h₃
  rw [mul_assoc 25,mul_assoc 2,← sq] at h₂
  unfold szabo
  by_cases ht' : n < 20*B.card
  · have hm := middle_high l hn ht'
    omega
  have hm := middle_low l hn hs
  have ht'' := Nat.mul_le_mul_right n (le_of_not_gt ht')
  rw [mul_assoc 20,← sq] at ht''
  omega

end WorstPoint


end
end Conjectures.Erdos272
