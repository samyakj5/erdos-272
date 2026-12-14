module

public import Conjectures.Erdos272.TerraceMarks
public import Conjectures.Erdos272.SealStripe

/-! Numerical charges with conditional exposure and first-stripe deductions. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace ShortBound.AtollReach.SealRate
open Holes CloseRows Reach
open Hit (Base laterG)
variable {n k s t d H N M Q L u Δ lo hi : ℕ} {F G A : Family} {a : ℤ}
def per (N u k H s Δ Q i lo hi : ℕ) : ℕ :=
  let E := chargeAt N u k s Δ Q i lo hi 0
  let v := Trestle.fee k s i Q Δ lo
  let r := Maple.residual k s E 0 (laterG N k s H i (max v 1))
  if i = 0 ∨ 14 < v then r else min r (Pine.across N i s
    (if 1 < v then chargeAt N u k s Δ Q i lo hi 1 else 0) (laterG N k s H i v) v
    (running (width N u k s Δ Q i lo hi) v)
    (running (fun j => width N u k s Δ Q i lo hi (j+1)) (v-1))
    (running (fun j => width N u k s Δ Q i lo hi (j+2)) (v-2)))

theorem per_step (hhN : 300 ≤ N) (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hQ : n ≤ Q) (hr : Atoll.Valid Δ lo hi u) (hN : 150 ≤ N) (hn : N ≤ n) (hq : 0 < Q) (hi' : d*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (Atoll.zone n k s d A a) (atStep G s d)) :
    (atStep G s d).card*unit ≤ (Atoll.zone n k s d A a).card*unit +
      per N u k H s Δ Q d lo hi*n := by
  have h := l.atlas
  have hsub : atStep G s d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have hh := GulfRate.exposed N u h hb (hhN.trans hn) hq hi' hu k s 0
  rw [← zero] at hh
  have hz : Atoll.zone n k s d A a ⊆ Holes.allowed n A (Atoll.extent N Q k s d hi u 0*d) := by
    unfold Atoll.extent
    split
    next he =>
      rw [ite_eq_left rfl]
      exact Atoll.safe_sub (Atoll.safe h hhN hn hQ hu hb hr he)
    simpa only [Spur.extent,zero_mul,add_zero] using Atoll.zone_sub (n:=n) (k:=k) (s:=s) (d:=d) (A:=A) (a:=a)
  have he := (Nat.mul_le_mul_right unit (card_le_card hz)).trans hh
  have hp := hg.step_pos
  have hv : ∀ x z, (fans (column (atStep G s d) d x) z).card ≤ Trestle.fee k s d Q Δ lo :=
    fun x z => Trestle.fee_le l hg hsub hQ (by omega) hu hb.low x z
  have hf := Maple.first_residual hg hs he
    (Nat.le_add_right _ (0*n)) hv hN hn hH (hD.sub hsub)
  unfold per
  dsimp only
  by_cases hy : d = 0 ∨ 14 < Trestle.fee k s d Q Δ lo
  · rw [ite_eq_left hy]
    exact hf
  · rw [ite_eq_right hy,min_mul_of_nonneg _ _ (Nat.zero_le _)]
    have hu' := Pine.bound_second hg (hD.sub hsub) hN hn hv
      (labels_stripe hb hs l hg hsub hhN hn hQ hr hq hi' hp hu rfl hv)
      (firstWidth hb hs l hg hsub hhN hn hQ hr hq hi' hp hu hv)
      (column_cap hb hs l hg hsub hhN hn hQ hr hq hi' hp hu rfl hv)
    exact (le_min hf hu').trans (by rw [min_add_add_left])

end ShortBound.AtollReach.SealRate
end
end Conjectures.Erdos272

