module

public import Conjectures.Erdos272.LagoonShift
public import Conjectures.Erdos272.TidalAccess
public import Conjectures.Erdos272.SealLightDebt
public import Conjectures.Erdos272.SealLightPoint
public import Conjectures.Erdos272.MapleCheck
public import Conjectures.Erdos272.LagoonPoint

/-! Kernel inequalities for conditional and unconditional descent steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace ShortBound.SealLightCheck
open Holes
open GramCheck (level level_mono)
open Mid (Policy)
open ShortBound.Shoal (loss Valid)
open ShortBound.SealLightPoint (armPrice)
open HitCheck (room reserveRoot ceiling)
variable {n q h k H t Δ low r α β : ℕ} {G A : Family} {a : ℤ} {b₀ : Policy} {lift : Bool}

structure Inputs (lift : Bool) (b : Policy) (n h q : ℕ) (A G : Family) (a : ℤ) : Prop
    extends Data n (level lift h) A G a where
  view : Tidal.Access n G A h q
  start : 150 ≤ b.N
  boardLo : b.N ≤ n
  boardHi : n ≤ b.M
  center : ∃ c ∈ board n, ∀ S ∈ G, c ∉ S → level lift h+b.high ≤ S.card
  budget : ∀ k ≤ level lift h+b.high, ∀ t, 2 ≤ t → t ≤ 8 → 3*t ≤ k+1 → PairRay.Cliff.digit b.pt t ≠ 0 → PairRay.Cliff.Budget n k t (PairRay.Cliff.digit b.pt t)
  largeN : 300 ≤ b.N
  point : ∀ k H t, h ≤ H → H ≤ b.N → 2 ≤ t → t ≤ 8 →
    ∃ c : ℤ, ∀ x ∈ board n, x ≠ c → 2*mass G (rowWeight (level lift k+b.high) t) x*unit ≤
      ShortBound.SealLightPoint.limit b.N b.M (level lift k+b.high) H t*n^2
  dock_hit : ∀ k H t Δ α β σ r v, Valid Δ α β σ → Pine.Band n A α β → k ≤ h → h ≤ H → 4 ≤ k → 6 ≤ level lift k → 2 ≤ t → t ≤ 8 →
    3*t ≤ level lift k+1 → deficit n A*unit ≤ 4*Δ*n^2 → LagoonShift.above lift b k H 1 Δ α β σ r v = true → G.card*unit*t ≤
      armPrice lift b k H (Lagoon.cut b r) t*n + ShortBound.Seal.cost b.N b.M (level lift k) H t Δ α β σ*n^2 ∨ G.card*unit ≤ v*n^2

def weightEntry (lift : Bool) (b : Policy) (k H Δ low t α β σ X : ℕ) : Bool :=
  let P := SealLightDebt.loss b.N b.M (level lift k) t Δ α β σ b.high (PairRay.Cliff.digit b.pt t)
  let Z := room b H low * (t*(level lift k+b.high-1-t))
  let L := ShortBound.SealLightPoint.limit b.N b.M (level lift k+b.high) H t
  let j := X/(unit+1)
  let x := X%(unit+1)
  let D := t*(level lift k+b.high-1-t)
  let T := level lift k*b.M
  let A := T-(level lift k-1)^2
  decide (PairRay.Cliff.digit b.pt t ≠ 0 ∧ 2 ≤ t ∧ t ≤ 8 ∧ H ≤ b.N ∧ t+1 < level lift k ∧ 6 ≤ level lift k ∧ 3*t ≤ level lift k+1 ∧ P ≤ Z ∧
    b.M*ShortBound.Crest.square b.N Δ (PairRay.Cliff.digit b.pt t) t L α β x*A ≤ 4*(Z+j*D-P)*(Z+j*D-P)*T ∧
    (j=0 ∨ b.M*Tidal.forecast b.N Δ (PairRay.Cliff.digit b.pt t) t L α β x (Tidal.lifted b.N H j)*A ≤ 32*(Z-P)*(Z-P)*T))

def hitEntry (lift : Bool) (b : Policy) (k H Δ low t α β σ r : ℕ) : Bool :=
  let P := ShortBound.Seal.cost b.N b.M (level lift k) H t Δ α β σ
  let Z := room b H low*t
  decide (4 ≤ k ∧ 2 ≤ t ∧ t ≤ 8 ∧ 6 ≤ level lift k ∧ 3*t ≤ level lift k+1 ∧
    armPrice lift b k H (Lagoon.cut b r) t + P*b.N ≤ Z*b.N ∧
    LagoonShift.above lift b k H 1 Δ α β σ r (room b H low) = true)


def entry (lift : Bool) (b : Policy) (k H Δ low t r α β : ℕ) : Bool :=
  let hi := min β (Maple.exteriorCost Δ)
  let σ := if r < 2000 then 0 else r/2 % (unit+1)
  if 1000 ≤ r then decide (Valid Δ α hi σ) &&
    (if r%2=0 then weightEntry lift b k H Δ low t α hi σ (r/2/(unit+1)) else
    hitEntry lift b k H Δ low t α hi σ (r/2/(unit+1)))
  else false

theorem one (hbnd : Pine.Band n A α β) (l : Inputs lift b₀ n h q A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) (he : entry lift b₀ k H Δ low t r α β = true) :
    4*G.card*unit ≤ 4*room b₀ H low*n^2 + q*unit := by
  have ht' : Data n (level lift k) A G a :=
    { l.toData with big := fun _ hs => (level_mono lift hk).trans (l.big hs) }
  let hi := min β (Maple.exteriorCost Δ)
  have hh' : Pine.Band n A α hi :=
    by
      refine ⟨hbnd.low,?_⟩
      dsimp only [hi]
      rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
      exact le_min hbnd.high (Maple.outer l.atlas hu)
  unfold entry at he
  dsimp only at he
  split at he
  case isFalse => contradiction
  have hcR := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp he).1
  have he := (Bool.and_eq_true _ _ |>.mp he).2
  let σ := if r < 2000 then 0 else r/2 % (unit+1)
  split at he
  · unfold weightEntry at he
    simp only [decide_eq_true_eq] at he
    obtain ⟨hdt,ht₀,ht₁,hK,hpos,hk₆,hk',hp,ho,ho'⟩ := he
    have ht : 0 < t := by omega
    obtain ⟨c,hc₀⟩ := l.point k H t hh hK ht₀ ht₁
    have hc (x : ℤ) (hx : x ∈ board n) (hne : x ≠ c) :=
      (Nat.mul_le_mul_right unit (Nat.mul_le_mul_left 2 (Tidal.mass_le G x (level lift k+b₀.high) t))).trans
        (hc₀ x hx hne)
    have hp₀ : 0 < b₀.N := by have := l.start; omega
    let j := r/2/(unit+1)/(unit+1)
    let x := r/2/(unit+1)%(unit+1)
    let D := t*(level lift k+b₀.high-1-t)
    obtain ⟨c',he,hc'⟩ := l.center
    have hq' (S) (hs : S ∈ G) (hw : c' ∉ S) : level lift k+b₀.high ≤ S.card :=
      (Nat.add_le_add_right (level_mono lift hk) _).trans (hc' S hs hw)
    have hv := l.budget (level lift k+b₀.high) (Nat.add_le_add_right (level_mono lift hk) _)
      t ht₀ ht₁ (by omega) hdt
    have hw := SealLightDebt.full hcR l.largeN hh' ht' hk₆ l.boardLo l.boardHi hu hk' he hq' hv
    have hs := Nat.sub_add_cancel hp
    have hD : 0 < D := Nat.mul_pos ht (by omega : 0 < level lift k+b₀.high-1-t)
    by_cases hq : 4*j*n^2 ≤ q*unit
    · have hm := ShortBound.Crest.cliff_excess (X:=x) ht' hh' hp₀ l.boardLo hu
        hv
        (by omega : t < level lift k) hc l.boardHi ho
      have hh₀ := Nat.sub_add_cancel (hp.trans (Nat.le_add_right _ (j*D)))
      have hc : G.card*unit ≤ (room b₀ H low+j)*n^2 := by
        apply mul_cancel hD
        unfold D at *
        nlinarith only [hw,hm,congrArg (fun b : ℕ => b*n^2) hh₀]
      nlinarith only [hq,hc]
    have he := ho'.resolve_left (show j ≠ 0 by intro h; rw [h, mul_zero,zero_mul] at hq; omega)
    obtain ⟨U,K,b,d,v,hg,hi,hp',hd⟩ := l.view H hh
    have hj := Tidal.lifted_bound hd hp₀ l.boardLo (lt_of_not_ge hq)
    have hm := v.cliff_weighted (X:=x) ht' hh' hg hi hp' (l.largeN.trans l.boardLo) hp₀ l.boardLo l.boardHi
      hv (by omega : t < level lift k) hc hu hj he
    apply le_trans _ (Nat.le_add_right _ _)
    apply mul_cancel hD
    unfold D
    nlinarith only [hw,hm,congrArg (fun b : ℕ => b*n^2) hs]
  · suffices G.card*unit ≤ room b₀ H low*n^2 by nlinarith only [this,Nat.zero_le (q*unit)]
    unfold hitEntry at he
    simp only [decide_eq_true_eq] at he
    obtain ⟨hb,ht,ht',hk₆,hk',hp,hu'⟩ := he
    change armPrice lift b₀ k H (Lagoon.cut b₀ (r/2/(unit+1))) t + ShortBound.Seal.cost b₀.N b₀.M (level lift k) H t Δ α hi σ*b₀.N ≤ room b₀ H low*t*b₀.N at hp
    rcases l.dock_hit k H t Δ α hi σ _ _ hcR hh' hk hh hb hk₆ ht ht' hk' hu hu' with hm|hm
    case inr => exact hm
    have hN : 0 < b₀.N := by have := l.start; omega
    have ha : ShortBound.Seal.cost b₀.N b₀.M (level lift k) H t Δ α hi σ ≤ room b₀ H low*t :=
      Nat.le_of_mul_le_mul_right ((Nat.le_add_left ..).trans hp) hN
    have hh' := Nat.mul_le_mul_left (n-b₀.N) ha
    have ht'' : armPrice lift b₀ k H (Lagoon.cut b₀ (r/2/(unit+1))) t + ShortBound.Seal.cost b₀.N b₀.M (level lift k) H t Δ α hi σ*n ≤ room b₀ H low*t*n := by
      nlinarith only [hp,hh',congrArg (fun i => i*ShortBound.Seal.cost b₀.N b₀.M (level lift k) H t Δ α hi σ)
        (Nat.sub_add_cancel l.boardLo),congrArg (fun i => i*(room b₀ H low*t))
        (Nat.sub_add_cancel l.boardLo)]
    apply mul_cancel (show 0 < t by omega)
    nlinarith only [hm,Nat.mul_le_mul_right n ht'']

end ShortBound.SealLightCheck

end
end Conjectures.Erdos272
