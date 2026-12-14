module

public import Conjectures.Erdos272.GulfPrice
public import Conjectures.Erdos272.GulfQuota
public import Conjectures.Erdos272.QuayRate
public import Conjectures.Erdos272.Surf

/-! Equivalent cumulative prices. -/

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
def extra (N M k s d Δ lo hi u : ℕ) :=
  bif (k-ₙs-ₙ2)*ₙd*ₙunit ≤ₙ lo*ₙN || safe N M k s d hi u then 0 else
  let raw := label N 0 k s Δ M d lo hi 0 -ₙ lo
  bif cert N k s d u then low raw (ceilD ((s+ₙ1)*ₙd*ₙunit) N) else raw
def sum (N M k Δ lo hi u s : ℕ) :=
  bif s =ₙ 0 then 0 else
  Atoll.allowance N M (k-ₙs-ₙ2) (k-ₙs-ₙ1) Δ lo hi +ₙ
    ceilD (sm (fun j => extra N M k s (j+ₙ1) Δ lo hi u) (M/ₙ(k-ₙs-ₙ1))) N

variable {n N M k H s d j u Δ lo hi L C P v t : ℕ}

theorem extra_eq : extra N M k s d Δ lo hi u = Atoll.GulfRate.extra N M k s d Δ lo hi u := by
  simp only [extra, Spark.choose, Bool.or_eq_true, Nat.ble_eq, safe_eq, label_eq, cert_eq, low_eq]
  rfl

theorem sum_eq : sum N M k Δ lo hi u = Atoll.GulfRate.quota N M k Δ lo hi u := by
  funext s
  simp only [sum, Spark.choose, Nat.beq_eq, sm_eq, extra_eq]
  rfl

end ShortBound.GulfBridgeCode
end
end Conjectures.Erdos272
