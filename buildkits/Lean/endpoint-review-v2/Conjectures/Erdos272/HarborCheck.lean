module

public import Conjectures.Erdos272.HarborGate
public import Conjectures.Erdos272.MapleCheck
public import Conjectures.Erdos272.MistPoint

/-! Kernel inequalities for conditional and unconditional descent steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace ShortBound.HarborCheck
open Holes
open GramCheck (level level_mono)
open Mid (Policy)
open ShortBound.Mist (loss Valid)
open ShortBound.Glen (armPrice)
open HitCheck (room reserveRoot ceiling)
variable {n h k H t Δ low r α β : ℕ} {G A : Family} {a : ℤ} {b₀ : Policy} {lift : Bool}

structure Inputs (lift : Bool) (b : Policy) (n h : ℕ) (A G : Family) (a : ℤ) : Prop
    extends Data n (level lift h) A G a where
  start : 150 ≤ b.N
  boardLo : b.N ≤ n
  boardHi : n ≤ b.M
  budget : ∀ k ≤ level lift h, PairRay.RankPrime.total n k*unit ≤ b.pt*n^2
  largeN : 400 ≤ b.N
  point : ∀ k H t, h ≤ H → H ≤ b.N → 2 ≤ t → t ≤ 8 →
    ∃ c : ℤ, ∀ x ∈ board n, x ≠ c → 2*mass G (rowWeight (level lift k) t) x*unit ≤
      ShortBound.Mist.limit b.N b.M (level lift k) H t*n^2
  harbor_hit : ∀ k H t Δ α β σ r v, Valid Δ α β σ → Pine.Band n A α β → k ≤ h → h ≤ H → 4 ≤ k → 6 ≤ level lift k → 2 ≤ t → t ≤ 8 →
    3*t ≤ level lift k+1 → deficit n A*unit ≤ 4*Δ*n^2 → Harbor.above lift b k H 1 Δ α β σ r v = true → G.card*unit*t ≤
      armPrice lift b k H (Glen.cut b r) t*n + ShortBound.Mist.cost b.N b.M (level lift k) H t Δ α β σ*n^2 ∨ G.card*unit ≤ v*n^2

def weightEntry (lift : Bool) (b : Policy) (k H Δ low t α β σ X : ℕ) : Bool :=
  let P := loss b.N b.M (level lift k) t Δ α β σ
  let Z := room b H low * (t*(level lift k-1-t))
  let L := ShortBound.Mist.limit b.N b.M (level lift k) H t
  decide (2 ≤ t ∧ t ≤ 8 ∧ H ≤ b.N ∧ t+1 < level lift k ∧ 6 ≤ level lift k ∧ 3*t ≤ level lift k+1 ∧ P ≤ Z ∧
    b.M*ShortBound.Crest.square b.N Δ b.pt t L α β X ≤ 4*(Z-P)*(Z-P))

def hitEntry (lift : Bool) (b : Policy) (k H Δ low t α β σ r : ℕ) : Bool :=
  let P := ShortBound.Mist.cost b.N b.M (level lift k) H t Δ α β σ
  let Z := room b H low*t
  decide (4 ≤ k ∧ 2 ≤ t ∧ t ≤ 8 ∧ 6 ≤ level lift k ∧ 3*t ≤ level lift k+1 ∧
    armPrice lift b k H (Glen.cut b r) t + P*b.N ≤ Z*b.N ∧
    Harbor.above lift b k H 1 Δ α β σ r (room b H low) = true)


def entry (lift : Bool) (b : Policy) (k H Δ low t r α β : ℕ) : Bool :=
  let hi := min β (Maple.exteriorCost Δ)
  let σ := if r < 2000 then 0 else r/2 % (unit+1)
  if 1000 ≤ r then decide (Valid Δ α hi σ) &&
    (if r%2=0 then weightEntry lift b k H Δ low t α hi σ (r/2/(unit+1)) else
    hitEntry lift b k H Δ low t α hi σ (r/2/(unit+1)))
  else false

theorem one (hbnd : Pine.Band n A α β) (l : Inputs lift b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) (he : entry lift b₀ k H Δ low t r α β = true) :
    G.card*unit ≤ room b₀ H low*n^2 := by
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
    obtain ⟨ht₀,ht₁,hK,hpos,hk₆,hk',hp,ho⟩ := he
    have ht : 0 < t := by omega
    obtain ⟨c,hc⟩ := l.point k H t hh hK ht₀ ht₁
    have hp₀ : 0 < b₀.N := by have := l.start; omega
    have hm := ShortBound.Crest.weighted (X:=r/2/(unit+1)) ht' hh' hp₀ l.boardLo hu
      (l.budget (level lift k) (level_mono lift hk))
      (by omega : t < level lift k) hc ((Nat.mul_le_mul_right _ l.boardHi).trans ho)
    have hw := ShortBound.Mist.full_weighted hcR l.largeN hh' ht' hk₆ l.boardLo l.boardHi hu hk'
    have hs := Nat.sub_add_cancel hp
    apply mul_cancel (Nat.mul_pos ht (by omega : 0 < level lift k-1-t))
    nlinarith only [hw,hm,congrArg (fun b : ℕ => b*n^2) hs]
  · unfold hitEntry at he
    simp only [decide_eq_true_eq] at he
    obtain ⟨hb,ht,ht',hk₆,hk',hp,hu'⟩ := he
    change armPrice lift b₀ k H (Glen.cut b₀ (r/2/(unit+1))) t + ShortBound.Mist.cost b₀.N b₀.M (level lift k) H t Δ α hi σ*b₀.N ≤ room b₀ H low*t*b₀.N at hp
    rcases l.harbor_hit k H t Δ α hi σ _ _ hcR hh' hk hh hb hk₆ ht ht' hk' hu hu' with hm|hm
    case inr => exact hm
    have hN : 0 < b₀.N := by have := l.start; omega
    have ha : ShortBound.Mist.cost b₀.N b₀.M (level lift k) H t Δ α hi σ ≤ room b₀ H low*t :=
      Nat.le_of_mul_le_mul_right ((Nat.le_add_left ..).trans hp) hN
    have hh' := Nat.mul_le_mul_left (n-b₀.N) ha
    have ht'' : armPrice lift b₀ k H (Glen.cut b₀ (r/2/(unit+1))) t + ShortBound.Mist.cost b₀.N b₀.M (level lift k) H t Δ α hi σ*n ≤ room b₀ H low*t*n := by
      nlinarith only [hp,hh',congrArg (fun i => i*ShortBound.Mist.cost b₀.N b₀.M (level lift k) H t Δ α hi σ)
        (Nat.sub_add_cancel l.boardLo),congrArg (fun i => i*(room b₀ H low*t))
        (Nat.sub_add_cancel l.boardLo)]
    apply mul_cancel (show 0 < t by omega)
    nlinarith only [hm,Nat.mul_le_mul_right n ht'']

end ShortBound.HarborCheck

end
end Conjectures.Erdos272
