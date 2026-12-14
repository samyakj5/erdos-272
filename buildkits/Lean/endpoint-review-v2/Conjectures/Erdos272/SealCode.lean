module

public import Conjectures.Erdos272.BluffCost
public import Conjectures.Erdos272.SealBridgeDiscount
public import Conjectures.Erdos272.Seal
public import Conjectures.Erdos272.GulfQuotaPrice
public import Conjectures.Erdos272.FoamCheck

/-! Choosing the local alternatives also majorizes the total Foam.cost. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.SealCode
open Spark Foam Fuse
variable {n N M k H s d j u Δ lo hi L C P Q v t r g w X Y b q A B a code : ℕ}
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " <ₙ " => Nat.blt
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
open SealBridgeCode (qpriced qsave local_price)
def pool (N M k Δ lo hi u s : ℕ) :=
  min (GulfBridgeCode.sum N M k Δ lo hi u s) (min
    (Atoll.allowance N M (k-2*s-3) (k-s-1) Δ lo hi)
    (up (M/(k-s-1)*unit) N))

theorem pool_eq : Seal.budget N M k Δ lo hi u = pool N M k Δ lo hi u := by
  funext s
  simp only [Seal.budget, pool, GulfBridgeCode.sum_eq]

def qcost (code N M k H t Δ lo hi u : ℕ) :=
  sm (pool N M k Δ lo hi u) t +ₙ
    ceilD (sm (qpriced code N M k H t Δ lo hi u) (M/ₙ(k-ₙt)) -ₙ
      (bif 6 ≤ₙ M/ₙ(k-ₙt) then qsave code N M k H t Δ lo hi u 1+ₙqsave code N M k H t Δ lo hi u 3 else 0)) N
def qloss (code N M k t Δ lo hi u : ℕ) :=
  (k-ₙ2*ₙt)*ₙqcost code N M k M t Δ lo hi u +ₙ
    2*ₙsm (fun s => qcost code N M k M s Δ lo hi u) t


theorem bound :
    Seal.cost N M k H t Δ lo hi u ≤ qcost code N M k H t Δ lo hi u := by
  rw [Seal.cost,qcost,pool_eq,sm_eq]
  simp only [← SealBridgeCode.priced_eq, Surf.SealRate.discount, ← SealBridgeCode.save_eq]
  apply Nat.add_le_add_left
  apply Fuse.upper
  rw [sm_eq]
  simp only [Spark.choose, Nat.ble_eq]
  split
  next hg =>
    let ok' (d : ℕ) := 2 ≤ₙ t && 6 *ₙ (k -ₙ t) ≤ₙ N && ok N u (t-1) (2*d)
    exact rebates (f:=SealBridgeCode.priced N M k H t Δ lo hi u) (h:=qpriced code N M k H t Δ lo hi u)
      local_price hg (ok' 1) (ok' 3) (Reef.offer N M k H (t-1) 1 lo (SealBridgeCode.hue N (t*(2*1)) Δ lo hi u))
      (Reef.offer N M k H (t-1) 3 lo (SealBridgeCode.hue N (t*(2*3)) Δ lo hi u))
  exact (Nat.sub_le _ _).trans (running_le local_price)

theorem loss_bound :
    Seal.loss N M k t Δ lo hi u ≤ qloss code N M k t Δ lo hi u := by
  rw [Seal.loss,qloss,sm_eq]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ bound)
    (Nat.mul_le_mul_left _ (running_le (fun _ => bound)))

end ShortBound.SealCode
end
end Conjectures.Erdos272

