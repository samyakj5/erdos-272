module

public import Conjectures.Erdos272.FoamCost
public import Conjectures.Erdos272.LagoonCheck
public import Conjectures.Erdos272.LagoonForceCheck

/-! Specialized arithmetic verifier with exactly the same Boolean result. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.LagoonFoam
open Spark Foam
open Mid (Policy)
open GramCheck (level)
open Lagoon (cut armPrice densePrice)
open Surf (Valid)
open HitCheck (room)

def budget (lift : Bool) (N M k H r m v t q Δ α β u : ℕ) :=
  if lift then
    up (Lagoon.center N m t+coreCost N M (level lift k) t Δ α β u) t +
    up (Lagoon.outer N (H-1) q+Foam.cost N M v (H-1) q Δ α β u) q
  else
    up (Lagoon.center N m t+coreCost N M k t Δ α β u) t +
    up (LagoonShift.outer N k H r q+Foam.cost N M v (H-1) q Δ α β u) q

def above (lift : Bool) (b : Policy) (k H r Δ α β u i v : ℕ) : Bool :=
  let m := cut b i
  let t := i/10%10
  let q := i%10
  decide (b.ep ≤ m ∨ (H ≤ m ∧ b.ep ≤ b.N ∧ 2*H ≤ b.N ∧
    3*t ≤ level lift k+1 ∧ 2 ≤ t ∧ t ≤ 8 ∧ 6 ≤ m+1 ∧ 3*q ≤ m+2 ∧ 2 ≤ q ∧ q ≤ 8 ∧
    budget lift b.N b.M k H r b.ep (m+1) t q Δ α β u ≤ v))

def weightEntry (lift : Bool) (b : Policy) (k H Δ low t α β σ X : ℕ) : Bool :=
  let P := Foam.loss b.N b.M (level lift k) t Δ α β σ +
    b.high*(Foam.cost b.N b.M (level lift k) b.M t Δ α β σ + Swell.charge (level lift k) t b.pt)
  let Z := room b H low * (t*(level lift k+b.high-1-t))
  let L := ShortBound.Lagoon.limit b.N b.M (level lift k+b.high) H t
  let j := X/(unit+1)
  let x := X%(unit+1)
  let D := t*(level lift k+b.high-1-t)
  let T := level lift k*b.M
  let A := T-(level lift k-1)^2
  decide (2 ≤ t ∧ t ≤ 8 ∧ H ≤ b.N ∧ t+1 < level lift k ∧ 6 ≤ level lift k ∧ 3*t ≤ level lift k+1 ∧ P ≤ Z ∧
    b.M*ShortBound.Crest.square b.N Δ b.pt t L α β x*A ≤ 4*(Z+j*D-P)*(Z+j*D-P)*T ∧
    (j=0 ∨ b.M*Tidal.forecast b.N Δ b.pt t L α β x (Tidal.lifted b.N H j)*A ≤ 32*(Z-P)*(Z-P)*T))

def hitEntry (lift : Bool) (b : Policy) (k H Δ low t α β σ r : ℕ) : Bool :=
  let P := Foam.cost b.N b.M (level lift k) H t Δ α β σ
  let Z := room b H low*t
  decide (4 ≤ k ∧ 2 ≤ t ∧ t ≤ 8 ∧ 6 ≤ level lift k ∧ 3*t ≤ level lift k+1 ∧
    armPrice lift b k H (Lagoon.cut b r) t + P*b.N ≤ Z*b.N ∧
    above lift b k H 1 Δ α β σ r (room b H low) = true)

def entry (lift : Bool) (b : Policy) (k H Δ low t r α β : ℕ) : Bool :=
  let hi := min β (Maple.exteriorCost Δ)
  let σ := if r < 2000 then 0 else r/2 % (unit+1)
  if 1000 ≤ r then decide (Valid Δ α hi σ) &&
    (if r%2=0 then weightEntry lift b k H Δ low t α hi σ (r/2/(unit+1)) else
    hitEntry lift b k H Δ low t α hi σ (r/2/(unit+1)))
  else false

def forceHit (lift : Bool) (b : Policy) (k H Δ low t α β σ r : ℕ) : Bool :=
  let P := Foam.cost b.N b.M (level lift k) H t Δ α β σ
  let Z := room b H low*t
  decide (4 ≤ k ∧ 2 ≤ t ∧ t ≤ 8 ∧ 6 ≤ level lift k ∧ 3*t ≤ level lift k+1 ∧
    densePrice b k H (Lagoon.cut b r) t + P*b.N ≤ Z*b.N ∧
    above lift b k H 2 Δ α β σ r (room b H low) = true)

def forceEntry (lift : Bool) (b : Policy) (k H Δ low t r α β : ℕ) : Bool :=
  let hi := min β (Maple.exteriorCost Δ)
  let σ := if r < 2000 then 0 else r/2 % (unit+1)
  if 1000 ≤ r then decide (Valid Δ α hi σ) &&
    (if r%2=0 then weightEntry lift b k H Δ low t α hi σ (r/2/(unit+1)) else
    forceHit lift b k H Δ low t α hi σ (r/2/(unit+1)))
  else false

variable {lift : Bool} {b : Policy} {k H r Δ α β u i v w t : ℕ}

theorem above_eq : above lift b k H r Δ α β u i v = LagoonShift.above lift b k H r Δ α β u i v := by
  simp only [above, budget, core_eq, cost_eq]
  rfl

theorem entry_eq : entry lift b k H Δ w t r α β = LagoonCheck.entry lift b k H Δ w t r α β := by
  simp only [entry, weightEntry, hitEntry, above_eq, loss_eq, cost_eq]
  rfl

theorem force_eq : forceEntry lift b k H Δ w t r α β = LagoonForceCheck.entry lift b k H Δ w t r α β := by
  simp only [forceEntry, weightEntry, forceHit, above_eq, loss_eq, cost_eq]
  rfl

theorem certify (h : entry lift b k H Δ w t r α β = true) :
    LagoonCheck.entry lift b k H Δ w t r α β = true := entry_eq.symm.trans h

theorem confirm (h : forceEntry lift b k H Δ w t r α β = true) :
    LagoonForceCheck.entry lift b k H Δ w t r α β = true := force_eq.symm.trans h

end ShortBound.LagoonFoam

end
end Conjectures.Erdos272
