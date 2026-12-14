module

public import Conjectures.Erdos272.SeasonFoam
public import Conjectures.Erdos272.SeasonCode

/-! A packed column certificate for the original finite entry. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.SeasonBluff
open Spark Foam Fuse Bluff
open Mid (Policy)
open GramCheck (level)
open Lagoon (cut)
open Season (armPrice densePrice)
open Surf (Valid)
open HitCheck (room)

def budget (mask : ℕ) (lift : Bool) (N M k H r m v t q Δ α β u : ℕ) :=
  if lift then
    up (Lagoon.center N m t+Foam.coreCost N M (level lift k) t Δ α β u) t +
    up (Lagoon.outer N (H-1) q+qcost mask N M v (H-1) q Δ α β u) q
  else
    up (Lagoon.center N m t+Foam.coreCost N M k t Δ α β u) t +
    up (LagoonShift.outer N k H r q+qcost mask N M v (H-1) q Δ α β u) q

def above (mask : ℕ) (lift : Bool) (b : Policy) (k H r Δ α β u i v : ℕ) : Bool :=
  let m := cut b i
  let t := i/10%10
  let q := i%10
  decide (b.ep ≤ m ∨ (H ≤ m ∧ b.ep ≤ b.N ∧ 2*H ≤ b.N ∧
    3*t ≤ level lift k+1 ∧ 2 ≤ t ∧ t ≤ 8 ∧ 6 ≤ m+1 ∧ 3*q ≤ m+2 ∧ 2 ≤ q ∧ q ≤ 8 ∧
    budget mask lift b.N b.M k H r b.ep (m+1) t q Δ α β u ≤ v))

def weightEntry (code : ℕ) (lift : Bool) (b : Policy) (k H Δ low t α β σ X : ℕ) : Bool :=
  let P := SeasonCode.qloss code b.N b.M (level lift k) t Δ α β σ +
    b.high*(SeasonCode.qcost code b.N b.M (level lift k) b.M t Δ α β σ + Swell.charge (level lift k) t b.pt)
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

def hitEntry (code mask : ℕ) (lift : Bool) (b : Policy) (k H Δ low t α β σ r : ℕ) : Bool :=
  let P := SeasonCode.qcost code b.N b.M (level lift k) H t Δ α β σ
  let Z := room b H low*t
  decide (4 ≤ k ∧ 2 ≤ t ∧ t ≤ 8 ∧ 6 ≤ level lift k ∧ 3*t ≤ level lift k+1 ∧
    armPrice lift b k H (Lagoon.cut b r) t + P*b.N ≤ Z*b.N ∧
    above mask lift b k H 1 Δ α β σ r (room b H low) = true)

def entry (code mask : ℕ) (lift : Bool) (b : Policy) (k H Δ low t r α β : ℕ) : Bool :=
  let hi := min β (Maple.exteriorCost Δ)
  let σ := if r < 2000 then 0 else r/2 % (unit+1)
  if 1000 ≤ r then decide (Valid Δ α hi σ) &&
    (if r%2=0 then weightEntry code lift b k H Δ low t α hi σ (r/2/(unit+1)) else
    hitEntry code mask lift b k H Δ low t α hi σ (r/2/(unit+1)))
  else false

def forceHit (code mask : ℕ) (lift : Bool) (b : Policy) (k H Δ low t α β σ r : ℕ) : Bool :=
  let P := SeasonCode.qcost code b.N b.M (level lift k) H t Δ α β σ
  let Z := room b H low*t
  decide (4 ≤ k ∧ 2 ≤ t ∧ t ≤ 8 ∧ 6 ≤ level lift k ∧ 3*t ≤ level lift k+1 ∧
    densePrice b k H (Lagoon.cut b r) t + P*b.N ≤ Z*b.N ∧
    above mask lift b k H 2 Δ α β σ r (room b H low) = true)

def forceEntry (code mask : ℕ) (lift : Bool) (b : Policy) (k H Δ low t r α β : ℕ) : Bool :=
  let hi := min β (Maple.exteriorCost Δ)
  let σ := if r < 2000 then 0 else r/2 % (unit+1)
  if 1000 ≤ r then decide (Valid Δ α hi σ) &&
    (if r%2=0 then weightEntry code lift b k H Δ low t α hi σ (r/2/(unit+1)) else
    forceHit code mask lift b k H Δ low t α hi σ (r/2/(unit+1)))
  else false


variable {lift : Bool} {b : Policy} {k H r Δ α β u i v w t N M m q code mask X : ℕ}

theorem budget_le : SeasonFoam.budget lift N M k H r m v t q Δ α β u ≤
    budget mask lift N M k H r m v t q Δ α β u := by
  unfold SeasonFoam.budget budget
  split <;> exact Nat.add_le_add_left (Fuse.upper (Nat.add_le_add_left bound _)) _

theorem above_le (h : above mask lift b k H r Δ α β u i v = true) :
    SeasonFoam.above lift b k H r Δ α β u i v = true := by
  simp only [above, SeasonFoam.above, decide_eq_true_eq] at h ⊢
  rcases h with h|⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk⟩
  · exact .inl h
  exact .inr ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,budget_le.trans hk⟩

theorem weight_le (h : weightEntry code lift b k H Δ w t α β u X = true) :
    SeasonFoam.weightEntry lift b k H Δ w t α β u X = true := by
  simp only [weightEntry, SeasonFoam.weightEntry, decide_eq_true_eq] at h ⊢
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := h
  have hm₀ := SeasonCode.loss_bound (code:=code) (N:=b.N) (M:=b.M) (k:=level lift k)
    (t:=t) (Δ:=Δ) (lo:=α) (hi:=β) (u:=u)
  have hm₁ := SeasonCode.bound (code:=code) (N:=b.N) (M:=b.M) (k:=level lift k) (H:=b.M)
    (t:=t) (Δ:=Δ) (lo:=α) (hi:=β) (u:=u)
  have hm := Nat.add_le_add hm₀ (Nat.mul_le_mul_left b.high (Nat.add_le_add_right hm₁
    (Swell.charge (level lift k) t b.pt)))
  refine ⟨ha,hb,hc,hd,he,hf,hm.trans hg,hh.trans ?_,hi.imp_right (fun h' => h'.trans ?_)⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hm _))
      (Nat.sub_le_sub_left hm _))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hm _))
      (Nat.sub_le_sub_left hm _))


theorem hit_le0 (h : hitEntry code mask lift b k H Δ w t α β u r = true) :
    SeasonFoam.hitEntry lift b k H Δ w t α β u r = true := by
  simp only [hitEntry, SeasonFoam.hitEntry, decide_eq_true_eq] at h ⊢
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := h
  exact ⟨ha,hb,hc,hd,he,(Nat.add_le_add_left (Nat.mul_le_mul_right _ SeasonCode.bound) _).trans hf,above_le hg⟩


theorem hit_le1 (h : forceHit code mask lift b k H Δ w t α β u r = true) :
    SeasonFoam.forceHit lift b k H Δ w t α β u r = true := by
  simp only [forceHit, SeasonFoam.forceHit, decide_eq_true_eq] at h ⊢
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := h
  exact ⟨ha,hb,hc,hd,he,(Nat.add_le_add_left (Nat.mul_le_mul_right _ SeasonCode.bound) _).trans hf,above_le hg⟩


theorem certify (code mask : ℕ) (h : entry code mask lift b k H Δ w t r α β = true) :
    SeasonCheck.entry lift b k H Δ w t r α β = true := by
  apply SeasonFoam.certify
  simp only [entry, SeasonFoam.entry] at h ⊢
  split at h
  next ha =>
    rw [ite_eq_left ha]
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨h.1,?_⟩
    have hx := h.2
    split at hx
    next hb =>
      rw [ite_eq_left hb]
      exact weight_le hx
    next hb =>
      rw [ite_eq_right hb]
      exact hit_le0 hx
  contradiction


theorem confirm (code mask : ℕ) (h : forceEntry code mask lift b k H Δ w t r α β = true) :
    SeasonForceCheck.entry lift b k H Δ w t r α β = true := by
  apply SeasonFoam.confirm
  simp only [forceEntry, SeasonFoam.forceEntry] at h ⊢
  split at h
  next ha =>
    rw [ite_eq_left ha]
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨h.1,?_⟩
    have hx := h.2
    split at hx
    next hb =>
      rw [ite_eq_left hb]
      exact weight_le hx
    next hb =>
      rw [ite_eq_right hb]
      exact hit_le1 hx
  contradiction

end ShortBound.SeasonBluff

end
end Conjectures.Erdos272
