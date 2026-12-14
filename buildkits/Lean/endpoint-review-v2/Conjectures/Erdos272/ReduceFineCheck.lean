module

public import Conjectures.Erdos272.ReduceFineStep
public import Conjectures.Erdos272.ReduceRange

/-! Testing the improved step estimates over a specified range of second thresholds. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Finer
open Holes
open Mid (Policy Inputs room fits Step)
variable {a : ℤ} {H r Δ X low τ : ℕ} {C : ℕ → ℕ} {b₀ : Policy}

def entry (b : Policy) (k H Δ low t r : ℕ) : Bool :=
  let P := cost b.N k t Δ r
  let Z := room b H low*t
  decide (0 < t ∧ 0 < r ∧ 3*t ≤ k+1 ∧ P ≤ Z) && fits b k H Δ t (Z-P)


def valid (b : Policy) (k H : ℕ) : ℕ → List Step → Bool
  | _, [] => false
  | Δ, (low,t,r)::rs =>
    entry b k H Δ low t r && (decide (low = 0) || valid b k H low rs)


theorem one (l : Inputs b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) (he : entry b₀ k H Δ low t r = true) :
    G.card*unit ≤ room b₀ H low*n^2 := by
  unfold entry at he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨ht,hr,hk',hp⟩,ho⟩ := he
  have ht' : Data n k A G a :=
    { l.toData with big := fun _ hs => hk.trans (l.big hs) }
  have hm := l.checked hu hk hh ho
  have hc := full_count ht' l.start l.boardLo hr hu hk'
  have hs := Nat.sub_add_cancel hp
  apply mul_cancel ht
  unfold massSum at hm
  nlinarith only [hc,hm,congrArg (fun b : ℕ => b*n^2) hs]

theorem rows (l : Inputs b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) {rows : List Step} (he : valid b₀ k H Δ rows = true) :
    ∃ low, G.card*unit ≤ room b₀ H low*n^2 ∧ 4*low*n^2 ≤ deficit n A*unit := by
  induction rows generalizing Δ with
  | nil => simp [valid] at he
  | cons row rs ih =>
    rcases row with ⟨j,t,r⟩
    simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
    by_cases h : 4*j*n^2 ≤ deficit n A*unit
    · exact ⟨j,one l hu hk hh he.1,h⟩
    exact ih (le_of_not_ge h) (he.2.resolve_left (by rintro rfl; simp at h))


def Covers (b : Policy) (k H : ℕ) := ∃ rows : List Step, valid b k H 251000 rows = true


def Table (b : Policy) (lo hi : ℕ) := ∀ h : ℕ, lo ≤ h → h ≤ hi → ∃ k H, k ≤ h ∧ h ≤ H ∧ Covers b k H

theorem finish (l : Inputs b₀ n h A G a) (ht : ∃ k H, k ≤ h ∧ h ≤ H ∧ Covers b₀ k H)
    (ho : b₀.lone = false) :
    4*G.card*unit ≤ 4*b₀.cap*n^2 + deficit n A*unit := by
  obtain ⟨k,H,hk,hH,rr,hr⟩ := ht
  obtain ⟨j,hj,hj'⟩ := rows l (Mid.ceiling (l.start.trans l.boardLo) A) hk hH hr
  simp only [room,Mid.reserveRoot,ho,Bool.false_eq_true,ite_false,Nat.sub_zero] at hj
  nlinarith only [hj,hj']

end ShortBound.Finer

end
end Conjectures.Erdos272
