module

public import Conjectures.Erdos272.GulfSum
public import Conjectures.Erdos272.GulfPrice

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


def rateV (k s d M Δ lo : ℕ) :=
  bif 4*ₙΔ ≤ₙ unit then
    low (fan k s d M)
      (2+ₙ(Trestle.bill Δ lo*ₙM/ₙunit+ₙ1+ₙ(3*ₙAtoll.pen s d+ₙ4)*ₙd)/ₙ((k-ₙs-ₙ1)*ₙd))
  else fan k s d M

def hue (N r Δ a b u : ℕ) :=
  let v := (u-ₙa)*ₙ708/ₙ1000+ₙ3334
  bif b+ₙv ≤ₙ u && 4*ₙΔ*ₙunit+ₙa^ₙ2 <ₙ 2*ₙ(v-ₙ3334)^ₙ2+ₙ2*ₙunit*ₙa &&
      (2*ₙv+ₙb)*ₙN+ₙ2*ₙr*ₙunit ≤ₙ unit*ₙN then b+ₙv else u

theorem rate_eq' {k s d M Δ lo : ℕ} : rateV k s d M Δ lo = Trestle.fee k s d M Δ lo := by
  simp only [rateV, Spark.choose,Nat.ble_eq,low_eq,fan_eq]
  rfl

theorem hue_eq {N r Δ lo hi u : ℕ} : hue N r Δ lo hi u = Terrace.shade N r Δ lo hi u := by
  simp only [hue, Spark.choose,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,and_assoc]
  rfl
def basic (N u k H s Δ M d lo hi : ℕ) :=
  let v := rateV k s d M Δ lo
  let g := fee N k s H d (high v 1)
  let E := label N u k s Δ M d lo hi 0
  let r := pay k s E g
  bif d =ₙ 0 || 14 <ₙ v then r else
  let X := fee N k s H d v
  let E1 := bif 1 <ₙ v then label N u k s Δ M d lo hi 1 else 0
  let F := sm (fun j => width N u k s Δ M d lo hi (j+ₙ2)) (v-ₙ2)
  let q := sm (fun j => width N u k s Δ M d lo hi (j+ₙ1)) (v-ₙ1)
  let b := sm (width N u k s Δ M d lo hi) v
  low r (across N d s E1 X v b q F)
def per (N k H s Δ M d lo hi u P : ℕ) :=
  let v := rateV k s d M Δ lo
  let g := fee N k s H d (high v 1)
  let r := P+ₙbasic N u k H s Δ M d lo hi
  let p := bif ok N u s d then low r (arc k s g (hue N ((s+1)*d) Δ lo hi u) P (disc N k s d lo)) else r
  bif safe N M k s d hi u then low p (P+ₙ(hue N ((s+1)*d) Δ lo hi u)+ₙ(2*ₙs+ₙ2*ₙd+ₙhi*ₙM/ₙunit)*ₙg) else p
def payStep (N M k H s Δ d lo hi u : ℕ) (pr : ℕ × ℕ) : ℕ × ℕ :=
  let p := per N k H s Δ M d lo hi u pr.1
  let v := rateV k s d M Δ lo
  bif 14 <ₙ v then (p,p) else
    let C := pr.2+ₙcolumn N M k s Δ d lo hi u v
    let z := low p (together N M k H s Δ d lo hi u v C)
    (z, low z C)

variable {n N M k H s d j u Δ lo hi L C P v t : ℕ}

theorem basic_eq : basic N u k H s Δ M d lo hi = AtollReach.GulfRate.per N u k H s Δ M d lo hi := by
  simp only [basic, Spark.choose, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, low_eq, high_eq,
    sm_eq, rate_eq', fee_eq, label_eq, width_fn, across_eq, pay_eq]
  rfl

theorem per_eq : per N k H s Δ M d lo hi u P = Sleet.GulfRate.per N k H s Δ M d lo hi u P := by
  simp only [per, Spark.choose, safe_eq, ok_eq, low_eq, high_eq, basic_eq, disc_eq, fee_eq, rate_eq', hue_eq, arc_eq]
  rfl

theorem step_eq (pr : ℕ × ℕ) : payStep N M k H s Δ d lo hi u pr = Sleet.GulfRate.coupled N M k H s Δ d lo hi u pr := by
  simp only [payStep, Spark.choose, Nat.blt_eq, low_eq, per_eq, rate_eq', column_eq, together_eq]
  rfl

end ShortBound.GulfBridgeCode
end
end Conjectures.Erdos272

