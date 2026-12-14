module

public import Conjectures.Erdos272.GulfCouple
public import Conjectures.Erdos272.SparkStep

/-! Arithmetic form of a single column step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.GulfBridgeCode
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


def evaluate (D p : ℕ) :=
  let u := p^ₙ2-ₙD
  let x := low (root u 8 p) p
  bif x*ₙx ≤ₙ u then x else x-ₙ1

def rate (D p : ℕ) :=
  let y := evaluate D p
  bif D+ₙy^ₙ2 ≤ₙ p^ₙ2 then p-ₙy else unit

def limit (Δ lo hi z : ℕ) :=
  bif hi <ₙ z then hi+ₙrate (4*ₙΔ*ₙunit-ₙlo*ₙ(2*ₙunit-ₙlo)) (2*ₙ(z-ₙhi)) else unit

def label (N u k s Δ M d lo hi j : ℕ) :=
  let z := spread N M k s d hi u j*ₙd*ₙunit/ₙM
  low (Spark.label N u k s Δ M d lo hi j) (limit Δ lo hi z)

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

theorem eval_eq : evaluate Δ u = CoastReach.trial Δ u := by
  simp only [evaluate, CoastReach.trial, Spark.choose, Nat.ble_eq, low_eq]
  rfl

theorem rate_eq : rate Δ u = CoastReach.checked Δ u := by
  simp only [rate, CoastReach.checked, Spark.choose, Nat.ble_eq, eval_eq]
  rfl

theorem limit_eq : limit Δ lo hi u = CoastReach.smallCharge Δ lo hi u := by
  simp only [limit, CoastReach.smallCharge, Spark.choose, Nat.blt_eq, rate_eq]
  rfl

theorem label_eq : label N u k s Δ M d lo hi j = AtollReach.GulfRate.chargeAt N u k s Δ M d lo hi j := by
  simp only [label, low_eq, Spark.label_eq, spread_eq, limit_eq, AtollReach.GulfRate.chargeAt]
  rfl

theorem width_fn : width N u k s Δ M d lo hi = AtollReach.GulfRate.width N u k s Δ M d lo hi := by
  funext j
  rw [width,label_eq]
  rfl

theorem column_eq : column N M k s Δ d lo hi u v = Sleet.GulfRate.columnCost N M k s Δ d lo hi u v := by
  simp only [column, Spark.choose, Nat.blt_eq, label_eq, sm_eq, width_fn]
  rfl

theorem together_eq : together N M k H s Δ d lo hi u v C = Sleet.GulfRate.together N M k H s Δ d lo hi u v C := by
  simp only [together, Spark.choose, Nat.ble_eq, low_eq, broad, narrow, disc_eq, fee_eq,
    sm_eq, width_fn]
  rfl

end ShortBound.GulfBridgeCode
end
end Conjectures.Erdos272
