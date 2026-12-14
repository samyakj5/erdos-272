module

public import Conjectures.Erdos272.SealCouple
public import Conjectures.Erdos272.GulfPrice

/-! Arithmetic form of a single column step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.SealBridgeCode
open Spark
open Atoll (suitable secured eligible)
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " <ₙ " => Nat.blt
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq


def ready (N M k s d Δ lo u : ℕ) :=
  let B := Trestle.bill Δ lo*ₙM/ₙunit
  let p := Atoll.pen s d
  let W := (k-ₙs-ₙ1)*ₙd
  4*ₙΔ ≤ₙ unit && ok N u (p+ₙ1) d &&
    B+ₙ(p+ₙ1)*ₙd ≤ₙ W && B+ₙ(p+ₙ2)*ₙd ≤ₙ W+ₙ1+ₙceilD (lo*ₙN) unit

def label (N u k s Δ M d lo hi j : ℕ) :=
  let p := GulfBridgeCode.label N u k s Δ M d lo hi j
  bif 0 <ₙ j && ready N M k s d Δ lo u && hi <ₙ p then hi else p

def width (N u k s Δ M d lo hi j : ℕ) := label N u k s Δ M d lo hi j *ₙ M/ₙ(d*ₙunit) +ₙ 2

def column (N M k s Δ d lo hi u v : ℕ) :=
  (bif 1 <ₙ v then label N u k s Δ M d lo hi 1 else 0) +ₙ
  ceilD ((sm (fun j => width N u k s Δ M d lo hi (j+ₙ2)) (v-ₙ2)+ₙs*ₙv)*ₙunit) N
def together (N M k H s Δ d lo hi u v C : ℕ) :=
  let g := fee N k s H d v
  let L := disc N k s d lo
  let q := sm (fun j => width N u k s Δ M d lo hi (j+ₙ1)) (v-ₙ1)
  let b := sm (width N u k s Δ M d lo hi) v
  let y := jointly N d s v b q g C L 0
  bif v ≤ₙ 2 then y else
    let b' := sm (width N u k s Δ M d lo hi) (low v 2)
    let q' := sm (fun j => width N u k s Δ M d lo hi (j+ₙ1)) (low v 2-ₙ1)
    low y (jointly N d s (low v 2) b' q' g C L 1)
variable {n N M k H s d j u Δ lo hi L C P v t : ℕ}

theorem ready_eq : (ready N M k s d Δ lo u = true) = SealGeometry.ready N M k s d Δ lo u := by
  simp only [ready, SealGeometry.ready, Bool.and_eq_true, Nat.ble_eq, ok_eq, and_assoc]
  rfl

theorem label_eq : label N u k s Δ M d lo hi j = AtollReach.SealRate.chargeAt N u k s Δ M d lo hi j := by
  simp only [label, GulfBridgeCode.label_eq, AtollReach.SealRate.chargeAt, AtollReach.SealRate.cut,
    Spark.choose]
  split <;> rename_i h <;> simp only [Bool.and_eq_true, Nat.blt_eq, ready_eq, and_assoc] at h
  · exact (ite_eq_left h).symm
  exact (ite_eq_right h).symm

theorem width_fn : width N u k s Δ M d lo hi = AtollReach.SealRate.width N u k s Δ M d lo hi := by
  funext j
  rw [width,label_eq]
  rfl

theorem column_eq : column N M k s Δ d lo hi u v = Sleet.SealRate.columnCost N M k s Δ d lo hi u v := by
  simp only [column, Spark.choose, Nat.blt_eq, label_eq, sm_eq, width_fn]
  rfl

theorem together_eq : together N M k H s Δ d lo hi u v C = Sleet.SealRate.together N M k H s Δ d lo hi u v C := by
  simp only [together, Spark.choose, Nat.ble_eq, low_eq, broad, narrow, disc_eq, fee_eq,
    sm_eq, width_fn]
  rfl

end ShortBound.SealBridgeCode
end
end Conjectures.Erdos272
