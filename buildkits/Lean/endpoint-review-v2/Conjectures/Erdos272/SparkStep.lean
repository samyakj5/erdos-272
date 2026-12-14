module

public import Conjectures.Erdos272.SparkPay

/-! Arithmetic form of a single column step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Spark
open Atoll (suitable secured eligible)
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " <ₙ " => Nat.blt
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
def across (N d s E g v b q F : ℕ) :=
  let a := 2*ₙs+ₙ1
  let j := low d a
  high (ceilD (((a-ₙj)*ₙb+ₙj*ₙ(2+ₙq)+ₙa*ₙ(s*ₙv))*ₙunit) N)
      (E+ₙceilD ((F+ₙs*ₙv)*ₙunit) N+ₙceilD ((2*ₙs-ₙ1)*ₙb*ₙunit) N)+ₙs*ₙg
def basic (N u k H s Δ M d lo hi : ℕ) :=
  let v := fan k s d M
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
  let v := fan k s d M
  let g := fee N k s H d (high v 1)
  let r := P+ₙbasic N u k H s Δ M d lo hi
  let p := bif ok N u s d then low r (arc k s g u P (disc N k s d lo)) else r
  bif safe N M k s d hi u then low p (P+ₙu+ₙ(2*ₙs+ₙ2*ₙd+ₙhi*ₙM/ₙunit)*ₙg) else p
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
def payStep (N M k H s Δ d lo hi u : ℕ) (pr : ℕ × ℕ) : ℕ × ℕ :=
  let p := per N k H s Δ M d lo hi u pr.1
  let v := fan k s d M
  bif 14 <ₙ v then (p,p) else
    let C := pr.2+ₙcolumn N M k s Δ d lo hi u v
    let z := low p (together N M k H s Δ d lo hi u v C)
    (z, low z C)

variable {n N M k H s d j u Δ lo hi L C P v t : ℕ}

variable {b q E g r x B F : ℕ}
theorem width_fn : width N u k s Δ M d lo hi = AtollReach.width N u k s Δ M d lo hi :=
  funext fun _ => width_eq

theorem across_eq : across N d s E g v b q F = Pine.across N d s E g v b q F := by
  simp only [across, low_eq, high_eq]
  rfl

theorem basic_eq : basic N u k H s Δ M d lo hi = AtollReach.per N u k H s Δ M d lo hi := by
  simp only [basic, choose, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, low_eq, high_eq,
    sm_eq, fan_eq, fee_eq, label_eq, width_fn, across_eq, pay_eq]
  rfl

theorem per_eq : per N k H s Δ M d lo hi u P = Sleet.per N k H s Δ M d lo hi u P := by
  simp only [per, choose, safe_eq, ok_eq, low_eq, high_eq, basic_eq, disc_eq, fee_eq, fan_eq, arc_eq]
  rfl

theorem column_eq : column N M k s Δ d lo hi u v = Atoll.columnCost N M k s Δ d lo hi u v := by
  simp only [column, choose, Nat.blt_eq, label_eq, sm_eq, width_fn]
  rfl

theorem together_eq : together N M k H s Δ d lo hi u v C = Sleet.together N M k H s Δ d lo hi u v C := by
  simp only [together, choose, Nat.ble_eq, low_eq, broad, narrow, disc_eq, fee_eq,
    sm_eq, width_fn]
  rfl

theorem step_eq (pr : ℕ × ℕ) : payStep N M k H s Δ d lo hi u pr = Sleet.coupled N M k H s Δ d lo hi u pr := by
  simp only [payStep, choose, Nat.blt_eq, low_eq, per_eq, fan_eq, column_eq, together_eq]
  rfl

end ShortBound.Spark
end
end Conjectures.Erdos272
