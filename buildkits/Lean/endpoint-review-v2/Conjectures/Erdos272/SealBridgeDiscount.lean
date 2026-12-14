module

public import Conjectures.Erdos272.SealBridgeSelect
public import Conjectures.Erdos272.FuseRefund
public import Conjectures.Erdos272.FoamCheck

/-! Choosing the local alternatives also majorizes the total Foam.cost. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.SealBridgeCode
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
def qpriced (code N M k H t Δ lo hi u i : ℕ) := (qroll code N M k H Δ lo hi u (i+ₙ1) t).1
def qsave (code N M k H t Δ lo hi u d : ℕ) :=
  bif 2 ≤ₙ t && 6*ₙ(k-ₙt) ≤ₙ N && ok N u (t-ₙ1) (2*ₙd) then
    qpriced code N M k H t Δ lo hi u (d-ₙ1)+ₙqpriced code N M k H t Δ lo hi u (2*ₙd-ₙ1) -ₙ
      Reef.offer N M k H (t-ₙ1) d lo (hue N (t*(2*d)) Δ lo hi u)
  else 0
theorem local_price (i : ℕ) : priced N M k H t Δ lo hi u i ≤ qpriced code N M k H t Δ lo hi u i :=
  monotone_roll.1

end ShortBound.SealBridgeCode
end
end Conjectures.Erdos272

