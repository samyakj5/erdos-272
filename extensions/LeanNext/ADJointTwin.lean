module

public import LeanNext.ADJointParity
public import LeanNext.ADJointWindows

/-!
paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-window.
When steps two and four are both occupied, the short cells whose
shifted endpoints have gcd two receive no primitive credit at step
two. Check the resulting prices at width forty on the 82-point board.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointTwin
open Finset WorstPoint ReserveGrid PairAggregate
open ADCommonData (chart49)
open ADShortParity (twins)
open ADJointParity (check)
noncomputable section

variable {F : Family} {W : Block} {n g h : ℕ} {c : ℤ}

def price (h : ℕ) :=
  if 9 ≤ h ∧ h ≤ 16 then
    match h with
    | 9 => 4175
    | 10 => 3930
    | 11 => 3870
    | 12 => 3695
    | 13 => 3605
    | 14 => 3245
    | 15 => 3215
    | _ => 3160
  else ADJointData.amount 40 h

section
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

private theorem at9 : check chart49 40 9 twins (price 9) = true := by decide +kernel
private theorem at10 : check chart49 40 10 twins (price 10) = true := by decide +kernel
private theorem at11 : check chart49 40 11 twins (price 11) = true := by decide +kernel
private theorem at12 : check chart49 40 12 twins (price 12) = true := by decide +kernel
private theorem at13 : check chart49 40 13 twins (price 13) = true := by decide +kernel
private theorem at14 : check chart49 40 14 twins (price 14) = true := by decide +kernel
private theorem at15 : check chart49 40 15 twins (price 15) = true := by decide +kernel
private theorem at16 : check chart49 40 16 twins (price 16) = true := by decide +kernel

end

private theorem passed (lo : 9 ≤ h) (hi : h ≤ 16) :
    check chart49 40 h twins (price h) = true := by
  interval_cases h
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15
  · exact at16

theorem slot (w : Witness F n c W) (hr : Right F c) (hm : 6 ≤ W.card)
    (hn : n = 82) (ready : ADCommonPrice.Ready chart49 49) (B : Finset ℕ)
    (_hb : B ⊆ ADSeries.outside F c g) (ho : Witnessed F c B)
    (act : 2 ∈ ADFront.mixed F c g) (four : 4 ∈ ADFront.mixed F c g) (room : g ≤ n) :
    ADFront.Slot (fun _ => 0) F n c B g 2 (price W.card) := by
  subst n
  by_cases mid : 9 ≤ W.card ∧ W.card ≤ 16
  · have live := ADShortParity.live_twins (d := 2) w room ho four
    exact ADJointParity.slotFront w hr hm B act ready (by decide) live (passed mid.1 mid.2)
  rw [price,ite_eq_right mid]
  · exact ADJointScan.single w hr hm B act ready (by decide) ADJointData.valid
  all_goals omega

end
end Conjectures.Erdos272.Middle.ADJointTwin
