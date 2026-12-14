module

public import Conjectures.Erdos272.SealBridgeStep
public import Conjectures.Erdos272.SealPrice
public import Conjectures.Erdos272.QuayRate
public import Conjectures.Erdos272.Surf

/-! Equivalent cumulative prices. -/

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
def roll (N M k H Δ lo hi u i t : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (0,0)
    (fun s v => bif s =ₙ 0 || M/ₙ(k-ₙs-ₙ1)<ₙi then (0,0) else payStep N M k H s Δ i lo hi u v) t
def priced (N M k H t Δ lo hi u i : ℕ) := (roll N M k H Δ lo hi u (i+ₙ1) t).1
def save (N M k H t Δ lo hi u d : ℕ) :=
  bif 2 ≤ₙ t && 6*ₙ(k-ₙt) ≤ₙ N && ok N u (t-ₙ1) (2*ₙd) then
    priced N M k H t Δ lo hi u (d-ₙ1)+ₙpriced N M k H t Δ lo hi u (2*ₙd-ₙ1) -ₙ
      Reef.offer N M k H (t-ₙ1) d lo (hue N (t*(2*d)) Δ lo hi u)
  else 0
variable {n N M k H s d j u Δ lo hi L C P v t : ℕ}
theorem roll_eq : roll N M k H Δ lo hi u d t = Sleet.SealRate.roll N M k H Δ lo hi u d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Sleet.SealRate.roll]
    change (bif t =ₙ 0 || M /ₙ (k -ₙ t -ₙ 1) <ₙ d then (0,0)
      else payStep N M k H t Δ d lo hi u (roll N M k H Δ lo hi u d t)) = _
    simp only [ih, Spark.choose, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, step_eq]
    rfl

theorem priced_eq : priced N M k H t Δ lo hi u = Surf.SealRate.price N M k H t Δ lo hi u := by
  funext i
  rw [priced, roll_eq]
  rfl

theorem save_eq : save N M k H t Δ lo hi u d = Surf.SealRate.save N M k H t Δ lo hi u d := by
  simp only [save, Spark.choose, Bool.and_eq_true, Nat.ble_eq, ok_eq, and_assoc, priced_eq, hue_eq]
  rfl

end ShortBound.SealBridgeCode
end
end Conjectures.Erdos272

