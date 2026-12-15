module

public import LeanNext.SevenBridgeAggregate
public import LeanNext.SevenBridgeSparse

/-!
The two-label fee at bottom layer nine with eight anchors. A large
ordinary deficit needs no two-label count, so the comparison uses
just four ranges up to 16000.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset WorstPoint ShortBound Holes
open scoped Classical BigOperators
noncomputable section

def feeTest (n : ℕ) :=
  band n 9 8 5900 3400 0 6000 0 10 &&
  strips n 9 8 5900 3400 6000 12000 21 6 &&
  strips n 9 8 5900 3400 12000 14000 24 7 &&
  strips n 9 8 5900 3400 14000 16000 28 8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem fee294 : feeTest 294 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 180000000 in
theorem feeRest : ∀ i : Fin 5, feeTest (295+i.val) = true := by decide +kernel

variable {n : ℕ} {A F : Family} {a c u : ℤ} {B Y : Block}

theorem fee_of_test (h : Atlas n A a) (lo : 294 ≤ n) (ok : feeTest n = true)
    (dd : deficit n A ≤ 16000) : Fee n 9 8 5900 3400 A := by
  simp only [feeTest,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨first,second⟩,third⟩,fourth⟩ := ok
  intro x G data base
  rcases le_total (deficit n A) 6000 with l | l
  · exact band_fee (by decide) (Nat.zero_le _) l (Nat.zero_le _) (outside_bound h l (by omega))
      first data base
  rcases le_total (deficit n A) 12000 with m | m
  · have oh : (exterior n A).card ≤ 21 := outside_bound h m (by omega)
    exact strips_fee (by decide) l m oh (by omega) second data base
  rcases le_total (deficit n A) 14000 with t | t
  · have oh : (exterior n A).card ≤ 24 := outside_bound h t (by omega)
    exact strips_fee (by decide) m t oh (by omega) third data base
  have oh : (exterior n A).card ≤ 28 := outside_bound h dd (by omega)
  exact strips_fee (by decide) t dd oh (by omega) fourth data base

theorem eight_of_test (w : Witness F n c B) (r : Second F c u Y)
    (order : Y.card ≤ B.card) (hk : Y.card = 8) (top : B.card ≤ 9)
    (lo : 294 ≤ n) (hi : n ≤ 299) (ok : feeTest n = true) : F.card ≤ szabo n := by
  rcases eight w r order hk top lo hi with yes | sp
  · exact yes
  obtain ⟨a,h⟩ := w.data
  exact sparse_eight w r hk order (by omega) lo hi sp (fee_of_test h.atlas lo ok)

theorem test_all (lo : 294 ≤ n) (hi : n ≤ 299) : feeTest n = true := by
  by_cases eq : n = 294
  · rw [eq]; exact fee294
  have pass := feeRest ⟨n-295,by omega⟩
  dsimp only at pass
  rwa [show 295+(n-295) = n by omega] at pass

theorem eight_low (w : Witness F n c B) (r : Second F c u Y)
    (order : Y.card ≤ B.card) (hk : Y.card = 8) (top : B.card ≤ 9)
    (lo : 294 ≤ n) (hi : n ≤ 299) : F.card ≤ szabo n :=
  eight_of_test w r order hk top lo hi (test_all lo hi)

end
end Conjectures.Erdos272.Middle.SevenBridge
