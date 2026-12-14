module

public import Conjectures.Erdos272.ShoalBluff
public import Conjectures.Erdos272.Lock301Check

/-! Check slots paid by the two small-witness alternatives. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Lock301Bluff
open Mid (Policy)
open GramCheck (level)
open HitCheck (room)
open Atoll (Valid)
def forceHit (code mask : ℕ) (lift : Bool) (b : Policy) (k H Δ low t α β σ r : ℕ) : Bool :=
  let P := ShoalCode.qcost code b.N b.M (level false k) (H-1) t Δ α β σ
  let Z := room b H low*t
  decide (4 ≤ k ∧ 2 ≤ t ∧ t ≤ 8 ∧ 6 ≤ level false k ∧ 3*t ≤ level false k+1 ∧
    Lock301.fee lift b k H (Lagoon.cut b r) t + P*b.N ≤ Z*b.N ∧
    ShoalBluff.above mask false b k H 2 Δ α β σ r (room b H low) = true)

def forceEntry (code mask : ℕ) (lift : Bool) (b : Policy) (k H Δ low t r α β : ℕ) : Bool :=
  let hi := min β (Maple.exteriorCost Δ)
  let σ := if r < 2000 then 0 else r/2 % (unit+1)
  if 1000 ≤ r then decide (Valid Δ α hi σ) &&
    (if r%2=0 then ShoalBluff.weightEntry code false b k H Δ low t α hi σ (r/2/(unit+1)) else
    forceHit code mask lift b k H Δ low t α hi σ (r/2/(unit+1)))
  else false


variable {lift : Bool} {b : Policy} {k H r Δ α β u i v w t N M m q code mask X : ℕ}

theorem hit_le1 (h : forceHit code mask lift b k H Δ w t α β u r = true) :
    Lock301Check.hitEntry lift b k H Δ w t α β u r = true := by
  simp only [forceHit, Lock301Check.hitEntry, decide_eq_true_eq] at h ⊢
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := h
  exact ⟨ha,hb,hc,hd,he,(Nat.add_le_add_left (Nat.mul_le_mul_right _ ShoalCode.bound) _).trans hf,ShoalFoam.above_eq.symm.trans (ShoalBluff.above_le hg)⟩


theorem confirm (code mask : ℕ) (h : forceEntry code mask lift b k H Δ w t r α β = true) :
    Lock301Check.entry lift b k H Δ w t r α β = true := by
  simp only [forceEntry, Lock301Check.entry] at h ⊢
  split at h
  next ha =>
    rw [ite_eq_left ha]
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨h.1,?_⟩
    have hx := h.2
    split at hx
    next hb =>
      rw [ite_eq_left hb]
      exact ShoalBluff.weight_le hx
    next hb =>
      rw [ite_eq_right hb]
      exact hit_le1 hx
  contradiction


end ShortBound.Lock301Bluff

end
end Conjectures.Erdos272
