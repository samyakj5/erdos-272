module

public import Conjectures.Erdos272.SealBridgeJoined


/-! The packed choices are untrusted upper bounds. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.SealBridgeCode
open Spark
variable {n N M k H s d j u Δ lo hi L C P Q v t r g w X Y b q A B a code : ℕ}
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " <ₙ " => Nat.blt
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
def prior (N M k H s Δ d lo hi u P : ℕ) :=
  bif s ≤ₙ 2 then (roll N M k H Δ lo hi u d s).1 else P
def pick (m N M k H s Δ d lo hi u : ℕ) (pr : ℕ × ℕ) :=
  let v := rateV k s d M Δ lo
  bif m ≤ₙ 2 && v ≤ₙ 14 && 0 <ₙ d then
    bif m =ₙ 0 then exactPair N M k H s Δ d lo hi u v pr.2 v 0
    else bif m =ₙ 1 && 2 <ₙ v then exactPair N M k H s Δ d lo hi u v pr.2 (low v 2) 1
    else exactSingle N M k H s Δ d lo hi u v pr.1
  else bif m =ₙ 5 && safe N M k s d hi u then
    pr.1+ₙ(hue N ((s+1)*d) Δ lo hi u)+ₙ(2*ₙs+ₙ2*ₙd+ₙhi*ₙM/ₙunit)*ₙfee N k s H d (high v 1)
  else bif m ≤ₙ 4 && ok N u s d then
    arc k s (fee N k s H d (high v 1)) (hue N ((s+1)*d) Δ lo hi u) (prior N M k H s Δ d lo hi u pr.1) (disc N k s d lo)
  else pr.1+ₙpay k s (label N u k s Δ M d lo hi 0) (fee N k s H d (high v 1))
def quick (code N M k H s Δ d lo hi u : ℕ) (pr : ℕ × ℕ) : ℕ × ℕ :=
  let a := Nat.land (Nat.shiftRight code (4*ₙ((d-ₙ1)*ₙ8+ₙs-ₙ1))) 15
  let v := rateV k s d M Δ lo
  let X := pick (Nat.land a 7) N M k H s Δ d lo hi u pr
  (X, bif a <ₙ 8 && v ≤ₙ 14 then pr.2+ₙcolumn N M k s Δ d lo hi u v else X)
def qroll (code N M k H Δ lo hi u i t : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (0,0)
    (fun s v => bif s =ₙ 0 || M/ₙ(k-ₙs-ₙ1)<ₙi then (0,0) else quick code N M k H s Δ i lo hi u v) t


variable {pr : ℕ × ℕ} {m : ℕ}

theorem prior_ge (hp : (roll N M k H Δ lo hi u d s).1 ≤ P) :
    (roll N M k H Δ lo hi u d s).1 ≤ prior N M k H s Δ d lo hi u P := by
  simp only [prior, Spark.choose]
  split
  · exact le_rfl
  exact hp

theorem prior_eq (hs : s ≤ 2) :
    (roll N M k H Δ lo hi u d s).1 = prior N M k H s Δ d lo hi u P := by
  simp only [prior, Spark.choose, Nat.ble_eq, ite_eq_left hs]

theorem prefer (hp : roll N M k H Δ lo hi u d s ≤ pr) :
    (payStep N M k H s Δ d lo hi u (roll N M k H Δ lo hi u d s)).1 ≤
      pick m N M k H s Δ d lo hi u pr := by
  simp only [pick, Spark.choose, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq]
  split
  next hy =>
    split
    · exact first hy.1.2 hp.2
    split
    next hm => exact second hy.1.2 hm.2 hp.2
    exact single hy.1.2 hy.2 hp.1
  split
  next he => exact local_safe he.2 hp.1
  split
  next he => exact local_arc he.2 (prior_ge hp.1) prior_eq
  exact local_pay hp.1

theorem supply (hp : roll N M k H Δ lo hi u d s ≤ pr) :
    payStep N M k H s Δ d lo hi u (roll N M k H Δ lo hi u d s) ≤
      quick code N M k H s Δ d lo hi u pr := by
  refine ⟨prefer hp,?_⟩
  simp only [quick, Spark.choose, Bool.and_eq_true, Nat.ble_eq]
  split
  next he => exact column_cap he.2 hp.2
  exact secondary.trans (prefer hp)

theorem monotone_roll : roll N M k H Δ lo hi u d t ≤ qroll code N M k H Δ lo hi u d t := by
  induction t with
  | zero => exact le_rfl
  | succ s ih =>
    change (bif s =ₙ 0 || M /ₙ (k -ₙ s -ₙ 1) <ₙ d then ((0,0) : ℕ × ℕ)
      else payStep N M k H s Δ d lo hi u (roll N M k H Δ lo hi u d s)) ≤
      (bif s =ₙ 0 || M /ₙ (k -ₙ s -ₙ 1) <ₙ d then (0,0)
      else quick code N M k H s Δ d lo hi u (qroll code N M k H Δ lo hi u d s))
    simp only [Spark.choose]
    split
    · exact le_rfl
    exact supply ih

end ShortBound.SealBridgeCode
end
end Conjectures.Erdos272

