module

public import Conjectures.Erdos272.SparkArithmetic

/-! Arithmetic form of label bounds. -/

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
def ok (N u s d : ℕ) := 0 <ₙ u && 2*ₙ(s+ₙ1)*ₙd*ₙunit ≤ₙ (unit-ₙu)*ₙN
def cert (N k s d u : ℕ) := 3*ₙs+ₙ3 ≤ₙ k && ok N u s d
def safe (N M k s d β u : ℕ) := cert N k s d u && β*ₙM <ₙ (k-ₙ2*ₙs-ₙ2)*ₙd*ₙunit
def spread (N M k s d β u j : ℕ) :=
  let z := k-ₙ2*ₙs-ₙ3+ₙj*ₙ(k-ₙ2*ₙs-ₙ1)
  bif safe N M k s d β u then
    bif j =ₙ 0 then k-ₙs-ₙ2
    else high z (low (N/ₙd) ((j+ₙ1)*ₙ(k-ₙs-ₙ1)-ₙ2))
  else z

def labelA (Δ z : ℕ) :=
  bif 4*ₙΔ*ₙunit+ₙ2*ₙz*ₙz <ₙ 2*ₙz*ₙunit then ceilD (2*ₙΔ*ₙunit) z else unit
def root (w : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | Nat.succ n, x => root w n ((x+ₙw/ₙx)/ₙ2)
def labelB (Δ z : ℕ) :=
  bif 4*ₙΔ*ₙunit+ₙz*ₙz <ₙ 2*ₙz*ₙunit then
    bif 2*ₙΔ*ₙunit <ₙ z*ₙz then
      let w := z*ₙz-ₙ2*ₙΔ*ₙunit
      let r := root w 5 z
      let E := z-ₙw/ₙ(r+ₙ1)
      bif 4*ₙΔ*ₙunit+ₙ2*ₙE*ₙE ≤ₙ 4*ₙz*ₙE then E else z+ₙ6667+ₙceilD (Δ*ₙunit) z
    else z+ₙ6667+ₙceilD (Δ*ₙunit) z
  else unit
def priceA (Δ z : ℕ) :=
  let y := low 490000 z
  low (labelA Δ y) (labelB Δ y)
def priceB (Δ lo hi z : ℕ) :=
  bif hi <ₙ z && lo ≤ₙ unit && lo ≤ₙ hi then
    let m := 4*ₙΔ*ₙunit-ₙlo*ₙ(2*ₙunit-ₙlo)
    let c := lo+ₙceilD m (2*ₙ(z-ₙlo))
    bif c+ₙz ≤ₙ unit+ₙlo then c else hi+ₙceilD m (2*ₙ(z-ₙhi))
  else unit
def priceC (Δ lo hi z : ℕ) :=
  bif hi <ₙ z then z+ₙ3334+ₙceilD (4*ₙΔ*ₙunit-ₙlo*ₙ(2*ₙunit-ₙlo)) (4*ₙ(z-ₙhi))
  else unit
def label (N u k s Δ M d lo hi j : ℕ) :=
  let z := spread N M k s d hi u j*ₙd*ₙunit/ₙM
  low (low (priceA Δ z) (priceB Δ lo hi z)) (priceC Δ lo hi z)
def width (N u k s Δ M d lo hi j : ℕ) := label N u k s Δ M d lo hi j *ₙ M/ₙ(d*ₙunit) +ₙ 2

variable {n N M k H s d j u Δ lo hi L C P v t : ℕ}

theorem ok_eq : (ok N u s d = true) = suitable N u s d := by
  simp only [ok, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
  rfl

theorem cert_eq : (cert N k s d u = true) = eligible N k s d u := by
  simp only [cert, Bool.and_eq_true, Nat.ble_eq, ok_eq]
  rfl

theorem safe_eq : (safe N M k s d hi u = true) = secured N M k s d hi u := by
  simp only [safe, Bool.and_eq_true, Nat.blt_eq, cert_eq]
  rfl

theorem spread_eq : spread N M k s d hi u j = Atoll.extent N M k s d hi u j := by
  simp only [spread, choose, safe_eq, Nat.beq_eq, high_eq, low_eq]
  rfl

theorem labelA_eq : labelA Δ j = labelRate Δ j := by
  simp only [labelA, choose, Nat.blt_eq]
  rfl

theorem root_eq (w n x : ℕ) : root w n x = Reach.iterateRoot w n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [root, Reach.iterateRoot,ih]
    rfl

theorem labelB_eq : labelB Δ j = Reach.alternate Δ j := by
  simp only [labelB, choose, Nat.blt_eq, Nat.ble_eq, root_eq]
  rfl

theorem priceA_eq : priceA Δ j = Reach.label Δ (min 490000 j) := by
  simp only [priceA, low_eq, labelA_eq, labelB_eq]
  rfl

theorem priceB_eq : priceB Δ lo hi j = Pine.roof Δ lo hi j := by
  simp only [priceB, choose, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, and_assoc]
  rfl

theorem priceC_eq : priceC Δ lo hi j = AtollReach.charge Δ lo hi j := by
  simp only [priceC, choose, Nat.blt_eq]
  rfl

theorem label_eq : label N u k s Δ M d lo hi j = AtollReach.chargeAt N u k s Δ M d lo hi j := by
  simp only [label, low_eq, priceA_eq, priceB_eq, priceC_eq, spread_eq,
    AtollReach.chargeAt, Pine.chargeAt, Reach.labelAt, spanRate, Reach.extent,
    Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel]
  rfl

theorem width_eq : width N u k s Δ M d lo hi j = AtollReach.width N u k s Δ M d lo hi j := by
  rw [width, label_eq]
  rfl

end ShortBound.Spark
end
end Conjectures.Erdos272
