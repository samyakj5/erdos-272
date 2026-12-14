module

public import Conjectures.Erdos272.CrestArchStripe

/-! Numerical charges with conditional exposure and first-stripe deductions. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace ShortBound.CrestReach
open Holes CloseRows Reach
open Hit (Base laterG)
variable {n k s t d H N M Q L Δ lo hi : ℕ} {F G A : Family} {a : ℤ}
def per (N k H s Δ Q i lo hi : ℕ) : ℕ :=
  let a := k-2*s-1
  let E := chargeAt k s Δ Q i lo hi 0
  let v := (Q-s*i)/(i*a)
  let r := Maple.residual k s E 0 (laterG N k s H i (max v 1))
  if i = 0 ∨ 14 < v then r else min r (Pine.across N i s
    (if 1 < v then chargeAt k s Δ Q i lo hi 1 else 0) (laterG N k s H i v) v
    (running (width k s Δ Q i lo hi) v)
    (running (fun j => width k s Δ Q i lo hi (j+1)) (v-1))
    (running (fun j => width k s Δ Q i lo hi (j+2)) (v-2)))

theorem per_step (hhN : 570 ≤ N) (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hN : 150 ≤ N) (hn : N ≤ n) (hq : 0 < Q) (hi' : d*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) (atStep G s d)) :
    (atStep G s d).card*unit ≤ (Holes.allowed n A ((k-2*s-3)*d)).card*unit +
      per N k H s Δ Q d lo hi*n := by
  have h := l.atlas
  have hsub : atStep G s d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have he := exposed h hb (hhN.trans hn) hq hi' hu k s 0
  rw [show Reach.extent k s 0 = k-2*s-3 by simp [Reach.extent]] at he
  have hp := hg.step_pos
  have hf := Maple.first_residual hg hs he
    (Nat.le_add_right _ (0*n)) (hg.fan_rate hi' hp) hN hn hH (hD.sub hsub)
  unfold per
  dsimp only
  by_cases hy : d = 0 ∨ 14 < (Q-s*d)/(d*(k-2*s-1))
  · rw [ite_eq_left hy]
    exact hf
  · rw [ite_eq_right hy,min_mul_of_nonneg _ _ (Nat.zero_le _)]
    have hu' := Pine.bound_second hg (hD.sub hsub) hN hn (hg.fan_rate hi' hp)
      (labels_stripe hb hs l hg hsub (hhN.trans hn) hq hi' hp hu (hg.fan_rate hi' hp))
      (firstWidth hb hs l hg hsub (hhN.trans hn) hq hi' hp hu (hg.fan_rate hi' hp))
      (column_cap hb hs l hg hsub (hhN.trans hn) hq hi' hp hu (hg.fan_rate hi' hp))
    exact (le_min hf hu').trans (by rw [min_add_add_left]; exact le_rfl)

end ShortBound.CrestReach
end
end Conjectures.Erdos272
