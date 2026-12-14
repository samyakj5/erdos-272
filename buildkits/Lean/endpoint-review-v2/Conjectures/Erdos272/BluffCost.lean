module

public import Conjectures.Erdos272.FuseRefund
public import Conjectures.Erdos272.FoamCheck

/-! Choosing the local alternatives also majorizes the total Foam.cost. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Bluff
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
      Reef.offer N M k H (t-ₙ1) d lo u
  else 0
def qcost (code N M k H t Δ lo hi u : ℕ) :=
  sm (Foam.sum N M k Δ lo hi u) t +ₙ
    ceilD (sm (qpriced code N M k H t Δ lo hi u) (M/ₙ(k-ₙt)) -ₙ
      (bif 6 ≤ₙ M/ₙ(k-ₙt) then qsave code N M k H t Δ lo hi u 1+ₙqsave code N M k H t Δ lo hi u 3 else 0)) N
def qloss (code N M k t Δ lo hi u : ℕ) :=
  (k-ₙ2*ₙt)*ₙqcost code N M k M t Δ lo hi u +ₙ
    2*ₙsm (fun s => qcost code N M k M s Δ lo hi u) t


theorem local_price (i : ℕ) : Foam.priced N M k H t Δ lo hi u i ≤ qpriced code N M k H t Δ lo hi u i :=
  monotone_roll.1

theorem bound :
    Foam.cost N M k H t Δ lo hi u ≤ qcost code N M k H t Δ lo hi u := by
  rw [Foam.cost,qcost]
  apply Nat.add_le_add_left
  apply Fuse.upper
  rw [sm_eq, sm_eq]
  simp only [Spark.choose, Nat.ble_eq]
  split
  next hg =>
    let ok' (d : ℕ) := 2 ≤ₙ t && 6 *ₙ (k -ₙ t) ≤ₙ N && ok N u (t-1) (2*d)
    exact rebates (f:=Foam.priced N M k H t Δ lo hi u) (h:=qpriced code N M k H t Δ lo hi u)
      local_price hg (ok' 1) (ok' 3) (Reef.offer N M k H (t-1) 1 lo u)
      (Reef.offer N M k H (t-1) 3 lo u)
  exact (Nat.sub_le _ _).trans (running_le local_price)

theorem loss_bound :
    Foam.loss N M k t Δ lo hi u ≤ qloss code N M k t Δ lo hi u := by
  rw [Foam.loss,qloss,sm_eq,sm_eq]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ bound)
    (Nat.mul_le_mul_left _ (running_le (fun _ => bound)))

end ShortBound.Bluff

end
end Conjectures.Erdos272
