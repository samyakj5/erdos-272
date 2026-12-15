module

public import LeanNext.FixedBridge16Local
public import LeanNext.FixedBridgeTiers
public import LeanNext.FixedBridge17

/-!
The fixed-pair comparison of Proposition lg:high, paper/tex/large.tex,
at threshold sixteen. Charge near-grid rows by the larger of the
three exceptional costs and bound the one-label classes separately.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge16
open Finset TriplePrice WorstPoint ShortBound
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n a : ℕ} {c x : ℤ}

def allowance (n a : ℕ) :=
  FixedBridge16Local.cost n a (FixedBridgeTiers.reduced n 16)

theorem charge (w : Witness F n c W) (r : Second F c x Y) (hu : n ≤ 299)
    (hk : 16 ≤ Y.card) (top : W.card ≤ 21)
    (raw : (near (FixedBridge.tall F c 16) 1).card ≤ a) :
    144*(FixedBridge.tall F c 16).card ≤
      (∑ X ∈ FixedBridge.tall F c 16, (privateSet X).card) + allowance n a := by
  have sub := FixedBridge.sub F c 16
  have bad := FixedBridge.bad F c 16
  have big := FixedBridge.large w r hk
  have slim := FixedBridgeTiers.thin w top (by decide : 6 ≤ 16) sub bad big
  exact FixedBridge16Local.charge (w.good.sub sub) (w.inside.sub sub) hu bad big raw slim

theorem high (w : Witness F n c W) (r : Second F c x Y) (hn : 100 ≤ n)
    (hu : n ≤ 299) (hk : 16 ≤ Y.card) (top : ¬ W.card ≤ 21) :
    F.card ≤ szabo n := by
  by_contra! bad
  have need : LargeHeightFastComplete.limit Y.card ≤ W.card := by
    rw [LargeHeightFastComplete.limit,ite_eq_left (show 10 ≤ Y.card by omega)]
    omega
  exact bad.not_ge (LargeHeightFastComplete.uniform w r hn hu (by omega) need
    (HeightConclusion.height w bad))

def row (n : ℕ) :=
  FixedBridgeBill.passes n 16 144 (allowance n (FixedBridgeTiers.total n 16))

section
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

private theorem first : scan (fun i => row (214+i)) 36 = true := by decide +kernel
private theorem last : scan (fun i => row (250+i)) 35 = true := by decide +kernel

end

theorem check (hn : 214 ≤ n) (hu : n ≤ 284) : row n = true := by
  by_cases i : n < 250
  · exact scan_block (f := row) (start := 214) (len := 36) first hn i
  exact scan_block (f := row) (start := 250) (len := 35) last (by omega) (by omega)

theorem upper (w : Witness F n c W) (r : Second F c x Y)
    (hn : 214 ≤ n) (hu : n ≤ 284) (hk : 16 ≤ Y.card) :
    F.card ≤ szabo n := by
  by_cases top : W.card ≤ 21
  · have raw := FixedBridgeTiers.family w top (by decide : 6 ≤ 16)
      (FixedBridge.sub F c 16) (FixedBridge.bad F c 16) (FixedBridge.large w r hk)
    have bill := charge w r (by omega) hk top raw
    exact FixedBridgeBill.paid w r (by decide : 4 ≤ 16) (by omega) hk hk bill (check hn hu)
  exact high w r (by omega) (by omega) hk top

def threshold (n : ℕ) := min 16 (FixedBridgeThirdRange.threshold n)

theorem bound (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 284) (hk : threshold n ≤ Y.card) :
    F.card ≤ szabo n := by
  by_cases small : n ≤ 213
  · apply FixedBridgeThirdRange.bound w r hn hu
    have cutoff : FixedBridgeThirdRange.threshold n ≤ 16 := by
      unfold FixedBridgeThirdRange.threshold
      split_ifs <;> omega
    rw [threshold,min_eq_right cutoff] at hk
    exact hk
  have eq : threshold n = 16 := by
    unfold threshold FixedBridgeThirdRange.threshold
    split_ifs <;> omega
  exact upper w r (by omega) hu (eq ▸ hk)

end
end Conjectures.Erdos272.Middle.FixedBridge16
