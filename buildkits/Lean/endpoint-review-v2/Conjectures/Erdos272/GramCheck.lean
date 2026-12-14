module

public import Conjectures.Erdos272.HitCheck
public import Conjectures.Erdos272.DescentGramPair
public import Conjectures.Erdos272.DescentGramRegular

/-! Numerical checker for the partial-overlap branch and the sparse shortest layer. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.GramCheck
open Holes
open Mid (Policy Step)
open Slope (loss full_weighted full_count)
open HitCheck (reserveRoot room slotsPrice slotsPrice_mono ceiling)
variable {a : ℤ} {H r Δ X low τ : ℕ} {b₀ : Policy} {lift : Bool}

def level (lift : Bool) (k : ℕ) := if lift then k+1 else k

theorem level_mono (lift : Bool) (h : k ≤ H) : level lift k ≤ level lift H := by
  unfold level
  split <;> omega

def hitPrice (lift : Bool) (b : Policy) (k H t : ℕ) :=
  if lift then HitCheck.hitPrice b k H t
  else WorstPoint.Gram.slots H (H*b.ep/b.high) * PairRay.Descent.scaled b.N (k-2)
    (PairRay.DescentArm.base1319 t) (PairRay.DescentArm.excess1319 t)

structure Inputs (lift : Bool) (b : Policy) (n h : ℕ) (A G : Family) (a : ℤ) : Prop
    extends Data n (level lift h) A G a where
  start : 150 ≤ b.N
  boardLo : b.N ≤ n
  boardHi : n ≤ b.M
  sum_pair : ∀ t k, k ≤ h → massSum G t*unit ≤ slotsPrice b k h t*n
  sum_hit : ∀ k H t Δ, k ≤ h → h ≤ H → 4 ≤ k → 2 ≤ t → t ≤ 8 → 3*t ≤ level lift k+1 →
    deficit n A*unit ≤ 4*Δ*n^2 → G.card*unit*t ≤
      hitPrice lift b k H t*n + Hit.cost b.N b.M (level lift k) H t Δ*n^2
  budget : ∀ k ≤ level lift h, PairRay.RankPrime.total n k*unit ≤ b.pt*n^2

def fits (lift : Bool) (b : Policy) (k H Δ t X : ℕ) : Bool :=
  let L := slotsPrice b k H t
  let P := level lift k-1-t
  let Q := Mill.square Δ b.pt t
  decide (L ≤ b.N*X ∨ (t+1 < level lift k ∧
    (L*Q ≤ 4*P*P*X*X*X ∨ b.M*Q ≤ 4*P*P*X*X)))

private theorem cube_bound {P L C M : ℕ} (hp : 0 < P)
    (h₁ : M ≤ L*n) (h₂ : 4*P^2*M^2 ≤ C*n^5)
    (h₃ : L*C ≤ 4*P*P*X*X*X) : M ≤ X*n^2 := by
  have hc : 4*P^2*M^3 ≤ 4*P^2*(X*n^2)^3 := by
    nlinarith only [Nat.mul_le_mul h₁ h₂,Nat.mul_le_mul_right (n^6) h₃]
  have := Nat.le_of_mul_le_mul_left hc (by positivity)
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp this


private theorem square_bound {P M Y : ℕ} (hp : 0 < P)
    (h₁ : 4*P^2*Y^2 ≤ M*n^5)
    (h₂ : n*M ≤ 4*P*P*X*X) : Y ≤ X*n^2 := by
  have hc : 4*P^2*Y^2 ≤ 4*P^2*(X*n^2)^2 := by
    nlinarith only [h₁,Nat.mul_le_mul_right (n^4) h₂]
  have := Nat.le_of_mul_le_mul_left hc (by positivity)
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp this

theorem checked (l : Inputs lift b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) (he : fits lift b₀ k H Δ t X = true) :
    massSum G t * unit ≤ X*n^2 := by
  have h₁ := (l.sum_pair t k hk).trans (Nat.mul_le_mul_right n (slotsPrice_mono b₀ hh))
  unfold fits at he
  simp only [decide_eq_true_eq] at he
  rcases he with hp|⟨hp,hw⟩
  · apply h₁.trans
    nlinarith only [Nat.mul_le_mul_right n hp,Nat.mul_le_mul_right (X*n) l.boardLo]
  have h₂ := RankPrime.scaled_moment (t:=t) l.toData (l.budget (level lift k) (level_mono lift hk)) hu (level_mono lift hk) (by omega)
  rcases hw with hw|hw
  · exact cube_bound (by omega) h₁ h₂ hw
  exact square_bound (by omega) h₂ ((Nat.mul_le_mul_right _ l.boardHi).trans hw)

def ordinaryEntry (lift : Bool) (b : Policy) (k H Δ low t r : ℕ) : Bool :=
  let P := Slope.cost b.N b.M (level lift k) t Δ r
  let Z := room b H low*t
  decide (0 < t ∧ 0 < r ∧ 3*t ≤ level lift k+1 ∧ P ≤ Z) && fits lift b k H Δ t (Z-P)

def weightEntry (lift : Bool) (b : Policy) (k H Δ low t : ℕ) : Bool :=
  let P := loss b.N b.M (level lift k) t Δ
  let Z := room b H low * (t*(level lift k-1-t))
  decide (0 < t ∧ t+1 < level lift k ∧ 3*t ≤ level lift k+1 ∧ P ≤ Z ∧
    b.M*Mill.square Δ b.pt t ≤ 4*(Z-P)*(Z-P))

def hitEntry (lift : Bool) (b : Policy) (k H Δ low t : ℕ) : Bool :=
  let P := Hit.cost b.N b.M (level lift k) H t Δ
  let Z := room b H low*t
  decide (4 ≤ k ∧ 2 ≤ t ∧ t ≤ 8 ∧ 3*t ≤ level lift k+1 ∧
    hitPrice lift b k H t + P*b.N ≤ Z*b.N)

def entry (lift : Bool) (b : Policy) (k H Δ low t r : ℕ) : Bool :=
  if r=0 then weightEntry lift b k H Δ low t else
  if r=999 then hitEntry lift b k H Δ low t else
  ordinaryEntry lift b k H Δ low t r

def valid (lift : Bool) (b : Policy) (k H : ℕ) : ℕ → List Step → Bool
  | _, [] => false
  | Δ, (low,t,r)::rs =>
    entry lift b k H Δ low t r && (decide (low = 0) || valid lift b k H low rs)


theorem one (l : Inputs lift b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) (he : entry lift b₀ k H Δ low t r = true) :
    G.card*unit ≤ room b₀ H low*n^2 := by
  have ht' : Data n (level lift k) A G a :=
    { l.toData with big := fun _ hs => (level_mono lift hk).trans (l.big hs) }
  unfold entry at he
  split at he
  · unfold weightEntry at he
    simp only [decide_eq_true_eq] at he
    obtain ⟨ht,hpos,hk',hp,ho⟩ := he
    have hm := RankPrime.weighted_moment ht' (l.budget (level lift k) (level_mono lift hk)) hu (by omega : t < level lift k)
      ((Nat.mul_le_mul_right _ l.boardHi).trans ho)
    have hw := full_weighted ht' l.start l.boardLo l.boardHi hu hk' ht
    have hs := Nat.sub_add_cancel hp
    apply mul_cancel (Nat.mul_pos ht (by omega : 0 < level lift k-1-t))
    nlinarith only [hw,hm,congrArg (fun b : ℕ => b*n^2) hs]
  split at he
  · unfold hitEntry at he
    simp only [decide_eq_true_eq] at he
    obtain ⟨hb,ht,ht',hk',hp⟩ := he
    have hm := l.sum_hit k H t Δ hk hh hb ht ht' hk' hu
    have hN : 0 < b₀.N := by have := l.start; omega
    have ha : Hit.cost b₀.N b₀.M (level lift k) H t Δ ≤ room b₀ H low*t :=
      Nat.le_of_mul_le_mul_right ((Nat.le_add_left ..).trans hp) hN
    have hh' := Nat.mul_le_mul_left (n-b₀.N) ha
    have ht'' : hitPrice lift b₀ k H t + Hit.cost b₀.N b₀.M (level lift k) H t Δ*n ≤ room b₀ H low*t*n := by
      nlinarith only [hp,hh',congrArg (fun i => i*Hit.cost b₀.N b₀.M (level lift k) H t Δ)
        (Nat.sub_add_cancel l.boardLo),congrArg (fun i => i*(room b₀ H low*t))
        (Nat.sub_add_cancel l.boardLo)]
    apply mul_cancel (show 0 < t by omega)
    nlinarith only [hm,Nat.mul_le_mul_right n ht'']
  unfold ordinaryEntry at he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨ht,hr,hk',hp⟩,ho⟩ := he
  have hm := checked l hu hk hh ho
  have hc := full_count ht' l.start l.boardLo l.boardHi hr hu hk'
  have hs := Nat.sub_add_cancel hp
  apply mul_cancel ht
  unfold massSum at hm
  nlinarith only [hc,hm,congrArg (fun b : ℕ => b*n^2) hs]

theorem rows (l : Inputs lift b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) {rows : List Step} (he : valid lift b₀ k H Δ rows = true) :
    ∃ low, G.card*unit ≤ room b₀ H low*n^2 ∧ 4*low*n^2 ≤ deficit n A*unit := by
  induction rows generalizing Δ with
  | nil => simp [valid] at he
  | cons row rs ih =>
    rcases row with ⟨j,t,r⟩
    simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
    by_cases h : 4*j*n^2 ≤ deficit n A*unit
    · exact ⟨j,one l hu hk hh he.1,h⟩
    exact ih (le_of_not_ge h) (he.2.resolve_left (by rintro rfl; simp at h))


def Covers (lift : Bool) (b : Policy) (k H : ℕ) := ∃ rows : List Step, valid lift b k H 254000 rows = true


def Table (lift : Bool) (b : Policy) (lo hi : ℕ) := ∀ h : ℕ, lo ≤ h → h ≤ hi → ∃ k H, k ≤ h ∧ h ≤ H ∧ Covers lift b k H

theorem finish (l : Inputs lift b₀ n h A G a) (ht : ∃ k H, k ≤ h ∧ h ≤ H ∧ Covers lift b₀ k H)
    (ho : b₀.lone = false) :
    4*G.card*unit ≤ 4*b₀.cap*n^2 + deficit n A*unit := by
  obtain ⟨k,H,hk,hH,rr,hr⟩ := ht
  obtain ⟨j,hj,hj'⟩ := rows l (ceiling (l.start.trans l.boardLo) A) hk hH hr
  simp only [room,reserveRoot,ho,Bool.false_eq_true,ite_false,Nat.sub_zero] at hj
  nlinarith only [hj,hj']


end ShortBound.GramCheck

end
end Conjectures.Erdos272
