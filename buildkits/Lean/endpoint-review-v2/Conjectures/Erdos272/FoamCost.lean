module

public import Conjectures.Erdos272.SparkStep
public import Conjectures.Erdos272.QuayRate
public import Conjectures.Erdos272.Surf

/-! Equivalent cumulative prices. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Foam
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
def extra (N M k s d Δ lo hi u : ℕ) :=
  bif (k-ₙs-ₙ2)*ₙd*ₙunit ≤ₙ lo*ₙN || safe N M k s d hi u then 0 else
  let raw := label N 0 k s Δ M d lo hi 0 -ₙ lo
  bif cert N k s d u then low raw (ceilD ((s+ₙ1)*ₙd*ₙunit) N) else raw
def sum (N M k Δ lo hi u s : ℕ) :=
  bif s =ₙ 0 then 0 else
  Atoll.allowance N M (k-ₙs-ₙ2) (k-ₙs-ₙ1) Δ lo hi +ₙ
    ceilD (sm (fun j => extra N M k s (j+ₙ1) Δ lo hi u) (M/ₙ(k-ₙs-ₙ1))) N

def priced (N M k H t Δ lo hi u i : ℕ) := (roll N M k H Δ lo hi u (i+ₙ1) t).1
def save (N M k H t Δ lo hi u d : ℕ) :=
  bif 2 ≤ₙ t && 6*ₙ(k-ₙt) ≤ₙ N && ok N u (t-ₙ1) (2*ₙd) then
    priced N M k H t Δ lo hi u (d-ₙ1)+ₙpriced N M k H t Δ lo hi u (2*ₙd-ₙ1) -ₙ
      Reef.offer N M k H (t-ₙ1) d lo u
  else 0
def cost (N M k H t Δ lo hi u : ℕ) :=
  sm (sum N M k Δ lo hi u) t +ₙ
    ceilD (sm (priced N M k H t Δ lo hi u) (M/ₙ(k-ₙt)) -ₙ
      (save N M k H t Δ lo hi u 1+ₙsave N M k H t Δ lo hi u 3)) N
def loss (N M k t Δ lo hi u : ℕ) :=
  (k-ₙ2*ₙt)*ₙcost N M k M t Δ lo hi u +ₙ
    2*ₙsm (fun s => cost N M k M s Δ lo hi u) t
def coreDue (N M k Δ lo hi u s : ℕ) :=
  sum N M k Δ lo hi u s +ₙ
  bif s =ₙ 0 then 0 else Atoll.allowance N M (Spur.extent k s 1) (Spur.extent k s 1) Δ lo hi
def coreCost (N M k t Δ lo hi u : ℕ) :=
  sm (coreDue N M k Δ lo hi u) t

variable {n N M k H s d j u Δ lo hi L C P v t : ℕ}

theorem roll_eq : roll N M k H Δ lo hi u d t = Sleet.roll N M k H Δ lo hi u d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Sleet.roll]
    change (bif t =ₙ 0 || M /ₙ (k -ₙ t -ₙ 1) <ₙ d then (0,0)
      else payStep N M k H t Δ d lo hi u (roll N M k H Δ lo hi u d t)) = _
    simp only [ih, Spark.choose, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, step_eq]
    rfl

theorem extra_eq : extra N M k s d Δ lo hi u = Atoll.extra N M k s d Δ lo hi u := by
  simp only [extra, Spark.choose, Bool.or_eq_true, Nat.ble_eq, safe_eq, label_eq, cert_eq, low_eq]
  rfl

theorem sum_eq : sum N M k Δ lo hi u = Atoll.quota N M k Δ lo hi u := by
  funext s
  simp only [sum, Spark.choose, Nat.beq_eq, sm_eq, extra_eq]
  rfl

theorem priced_eq : priced N M k H t Δ lo hi u = Surf.price N M k H t Δ lo hi u := by
  funext i
  rw [priced, roll_eq]
  rfl

theorem save_eq : save N M k H t Δ lo hi u d = Surf.save N M k H t Δ lo hi u d := by
  simp only [save, Spark.choose, Bool.and_eq_true, Nat.ble_eq, ok_eq, and_assoc, priced_eq]
  rfl

theorem cost_eq : cost N M k H t Δ lo hi u = Surf.cost N M k H t Δ lo hi u := by
  simp only [cost, sm_eq, sum_eq, priced_eq, save_eq]
  rfl

theorem loss_eq : loss N M k t Δ lo hi u = Surf.loss N M k t Δ lo hi u := by
  simp only [loss, sm_eq, cost_eq]
  rfl

theorem core_eq : coreCost N M k t Δ lo hi u = Quay.coreCost N M k t Δ lo hi u := by
  have he : coreDue N M k Δ lo hi u = Quay.coreDue N M k Δ lo hi u := by
    funext s
    simp only [coreDue, sum_eq, Spark.choose, Nat.beq_eq]
    rfl
  rw [coreCost, sm_eq, he]
  rfl

end ShortBound.Foam

end
end Conjectures.Erdos272
