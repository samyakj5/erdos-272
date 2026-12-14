module

public import Conjectures.Erdos272.SparkLabel

/-! Arithmetic form of the local price alternatives. -/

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
def fan (k s d M : ℕ) :=
  low ((M-ₙs*ₙd)/ₙ(d*ₙ(k-ₙ2*ₙs-ₙ1))) ((M+ₙAtoll.pen s d*ₙd)/ₙ(d*ₙ(k-ₙs-ₙ1)))
def fee (N k s H d v : ℕ) :=
  low (low (ceilD unit (k-ₙ2*ₙs-ₙ1)) (ceilD (2*ₙH*ₙunit) N)) (ceilD (low d H*ₙv*ₙunit) N)
def disc (N k s d lo : ℕ) := bif (k-ₙ2)*ₙd ≤ₙ N then (s-ₙ1)*ₙlo else 0
def rate (k s : ℕ) := (bif 4*ₙs+ₙ2 ≤ₙ k then 3 else 4)+ₙ2*ₙs
def line (v j r g u P c : ℕ) :=
  let w := (16*ₙr-ₙ64)*ₙv
  ceilD ((r^ₙ2*ₙv*ₙv-ₙw)*ₙu+ₙr^ₙ2*ₙv*ₙ(3*ₙj+ₙ2)*ₙg+ₙ(w-ₙ128)*ₙP-ₙ128*ₙc) w
def arc (k s g u P L : ℕ) :=
  let v := rate k s
  let c := high L ((P-ₙsm Crest.earlier s*ₙg)/ₙ(high 5 (rate k (s-ₙ1))-ₙ1))
  let x := ceilD (((v+ₙ2)^ₙ2-ₙ8)*ₙu+ₙ(v+ₙ2)*ₙ(3*ₙs+ₙ5)*ₙg-ₙ8*ₙL) 8
  low x (low (line v s 6 g u P c) (low (line v s 7 g u P c) (line v s 8 g u P c)))
def cash (C B s : ℕ) :=
  let h := (s-ₙ1)*ₙ(B*ₙB)
  let x := root (C*ₙC+ₙh) 4 (2*ₙC+ₙs*ₙB)
  let y := 1+ₙ(C+ₙx)/ₙ2
  bif C ≤ₙ y && h ≤ₙ 4*ₙy*ₙ(y-ₙC) then y else C+ₙceilD h (4*ₙC)
def pay (k s E g : ℕ) :=
  bif 4*ₙs+ₙ2 ≤ₙ k then cash (4*ₙE+ₙ5*ₙg) (2*ₙE+ₙ(3*ₙs+ₙ5)*ₙg) s
  else cash (5*ₙE+ₙ5*ₙs*ₙg) (2*ₙE+ₙ3*ₙs*ₙg) s
def jointly (N d s v b q g C L a : ℕ) :=
  let K := (2*ₙs+ₙ3+ₙa)^ₙ2
  let j := low K (8*ₙd)
  let y := (K-ₙj)*ₙb+ₙj*ₙ(2+ₙq)+ₙK*ₙ(s*ₙv)
  high (ceilD (ceilD (y*ₙunit) N+ₙ2*ₙ(s+ₙ1)^ₙ2*ₙg-ₙ8*ₙL) 8)
    (C+ₙceilD (ceilD ((2*ₙs+ₙ1+ₙa)^ₙ2*ₙb*ₙunit) N +ₙ 2*ₙ(s+ₙ1)^ₙ2*ₙg) 8)

variable {n N M k H s d j u Δ lo hi L C P v t : ℕ}

variable {b q E g r x B : ℕ}

theorem fan_eq : fan k s d M = Atoll.fanBound k s d M := by
  rw [fan,low_eq]
  rfl

theorem fee_eq : fee N k s H d v = Hit.laterG N k s H d v := by
  simp only [fee, low_eq]
  rfl

theorem disc_eq : disc N k s d lo = Crest.floorPay N k s d lo := by
  simp only [disc, choose, Nat.ble_eq]
  rfl

theorem rate_eq : rate k s = Pine.units k s := by
  simp only [rate, choose, Nat.ble_eq]
  rfl

theorem line_eq : line v j r g u P x = Crest.line v j r g u P x := rfl

theorem arc_eq : arc k s g u P L = Crest.arc k s g u P L := by
  simp only [arc, low_eq, high_eq, rate_eq, sm_eq]
  rfl

theorem cash_eq : cash C B s = Cedar.rootPrice C B s := by
  simp only [cash, choose, Bool.and_eq_true, Nat.ble_eq, root_eq]
  rfl

theorem pay_eq : pay k s E g = Maple.residual k s E 0 g := by
  simp only [pay, choose, Nat.ble_eq, cash_eq]
  rfl

theorem broad : jointly N d s v b q g C L 0 =
    max (Atoll.paySmall N d s v b q g L) (Atoll.payLarge N s b g C) := by
  simp only [jointly, low_eq, high_eq]
  rfl

theorem narrow : jointly N d s v b q g C L 1 =
    max (Sleet.paySmall N d s v b q g L) (Sleet.payLarge N s b g C) := by
  simp only [jointly, low_eq, high_eq]
  rfl

end ShortBound.Spark
end
end Conjectures.Erdos272
