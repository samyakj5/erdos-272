module

public import Conjectures.Erdos272.DescentGridPrice

/-! Explicit local prices for step sizes up to twelve. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ReserveGrid.Refined
def price (d : ℕ) :=
  if d < 2 then 9324 else
  if d < 3 then 7543 else
  if d < 4 then 6764 else
  if d < 5 then 6331 else
  if d < 6 then 6100 else
  if d < 7 then 5821 else
  if d < 8 then 5652 else
  if d < 10 then 5485 else
  5269

set_option maxHeartbeats 4000000 in
theorem price_data {d m : ℕ} (hd : 1 ≤ d) (hm : m*d ≤ 999) :
    ∃ b h c : ℕ, Works ((h:ℚ)/100) (price d-20*(c:ℚ)-164) ∧ Check b h c ∧ m ≤ b := by
  unfold price
  split
  next =>
    refine ⟨999,220,168,?_,stats1,?_⟩
    · norm_num [Works,qm,qt,qy,rate]
    have := (Nat.mul_le_mul_left m (show 1 ≤ d by omega)).trans hm
    omega
  split
  next =>
    refine ⟨499,210,95,?_,stats2,?_⟩
    · norm_num [Works,qm,qt,qy,rate]
    have := (Nat.mul_le_mul_left m (show 2 ≤ d by omega)).trans hm
    omega
  split
  next =>
    refine ⟨333,203,67,?_,stats3,?_⟩
    · norm_num [Works,qm,qt,qy,rate]
    have := (Nat.mul_le_mul_left m (show 3 ≤ d by omega)).trans hm
    omega
  split
  next =>
    refine ⟨249,198,53,?_,stats4,?_⟩
    · norm_num [Works,qm,qt,qy,rate]
    have := (Nat.mul_le_mul_left m (show 4 ≤ d by omega)).trans hm
    omega
  split
  next =>
    refine ⟨199,195,46,?_,stats5,?_⟩
    · norm_num [Works,qm,qt,qy,rate]
    have := (Nat.mul_le_mul_left m (show 5 ≤ d by omega)).trans hm
    omega
  split
  next =>
    refine ⟨166,191,38,?_,stats6,?_⟩
    · norm_num [Works,qm,qt,qy,rate]
    have := (Nat.mul_le_mul_left m (show 6 ≤ d by omega)).trans hm
    omega
  split
  next =>
    refine ⟨142,188,34,?_,stats7,?_⟩
    · norm_num [Works,qm,qt,qy,rate]
    have := (Nat.mul_le_mul_left m (show 7 ≤ d by omega)).trans hm
    omega
  split
  next =>
    refine ⟨124,185,30,?_,stats8,?_⟩
    · norm_num [Works,qm,qt,qy,rate]
    have := (Nat.mul_le_mul_left m (show 8 ≤ d by omega)).trans hm
    omega
  refine ⟨99,181,25,?_,stats10,?_⟩
  · norm_num [Works,qm,qt,qy,rate]
  have := (Nat.mul_le_mul_left m (show 10 ≤ d by omega)).trans hm
  omega

end ReserveGrid.Refined
end
end Conjectures.Erdos272
