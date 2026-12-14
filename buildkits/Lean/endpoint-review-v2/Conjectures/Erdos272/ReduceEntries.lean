module

public import Conjectures.Erdos272.ReduceScale

/-! A kernel-checkable table for short avoiders with two possible coverage modes. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Mid
open Holes
variable {a : ℤ} {H r Δ X low τ : ℕ} {C : ℕ → ℕ}

structure Policy where
  N : ℕ
  M : ℕ
  ep : ℕ
  high : ℕ
  pt : ℕ
  cap : ℕ
  lone : Bool

def slots (b : Policy) (H : ℕ) := if b.lone then (H/2)^2 else H^2+1
def fee (b : Policy) (t : ℕ) := unit + t*(if t ≤ 8 then b.ep else b.high)
def reserveRoot (b : Policy) (H : ℕ) :=
  if b.lone then min 40000 (up (H*unit) b.N) else 0
def room (b : Policy) (H low : ℕ) := b.cap + low - reserveRoot b H

variable {b₀ : Policy}

structure Inputs (b : Policy) (n h : ℕ) (A G : Family) (a : ℤ) : Prop extends Data n h A G a where
  start : 2000 ≤ b.N
  boardLo : b.N ≤ n
  boardHi : n ≤ b.M
  sum_pair : ∀ t, massSum G t*unit ≤ (slots b h*fee b t)*n
  budget : ∃ C τ, ErrorBudget n C τ ∧ τ*unit ≤ b.pt*n^2

def fits (b : Policy) (k H Δ t X : ℕ) : Bool :=
  let L := slots b H * fee b t
  let P := k-1-t
  let Q := square Δ b.pt t
  decide (L ≤ b.N*X ∨ (t+1 < k ∧
    (L*Q ≤ 4*P*P*X*X*X ∨ b.M*Q ≤ 4*P*P*X*X)))

def entry (b : Policy) (k H Δ low t r : ℕ) : Bool :=
  let P := cost b.N k t Δ r
  let Z := room b H low*t
  decide (0 < t ∧ 0 < r ∧ 3*t ≤ k+1 ∧ P ≤ Z) && fits b k H Δ t (Z-P)

abbrev Step := ℕ × ℕ × ℕ
def valid (b : Policy) (k H : ℕ) : ℕ → List Step → Bool
  | _, [] => false
  | Δ, (low,t,r)::rs =>
    entry b k H Δ low t r && (decide (low = 0) || valid b k H low rs)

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

theorem Inputs.checked (l : Inputs b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) (he : fits b₀ k H Δ t X = true) :
    massSum G t * unit ≤ X*n^2 := by
  have hm : slots b₀ h ≤ slots b₀ H := by
    unfold slots
    split
    · exact Nat.pow_le_pow_left (Nat.div_le_div_right hh) _
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hh _) _
  have h₁ := (l.sum_pair t).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm))
  unfold fits at he
  simp only [decide_eq_true_eq] at he
  rcases he with hp|⟨hp,hw⟩
  · apply h₁.trans
    nlinarith only [Nat.mul_le_mul_right n hp,Nat.mul_le_mul_right (X*n) l.boardLo]
  obtain ⟨C,τ,ht,hτ⟩ := l.budget
  have h₂ := scaled_moment (t:=t) l.toData ht hτ hu hk (by omega)
  rcases hw with hw|hw
  · exact cube_bound (by omega) h₁ h₂ hw
  exact square_bound (by omega) h₂ ((Nat.mul_le_mul_right _ l.boardHi).trans hw)

theorem Inputs.one (l : Inputs b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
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

theorem Inputs.rows (l : Inputs b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) {rows : List Step} (he : valid b₀ k H Δ rows = true) :
    ∃ low, G.card*unit ≤ room b₀ H low*n^2 ∧ 4*low*n^2 ≤ deficit n A*unit := by
  induction rows generalizing Δ with
  | nil => simp [valid] at he
  | cons row rs ih =>
    rcases row with ⟨j,t,r⟩
    simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
    by_cases h : 4*j*n^2 ≤ deficit n A*unit
    · exact ⟨j,l.one hu hk hh he.1,h⟩
    exact ih (le_of_not_ge h) (he.2.resolve_left (by rintro rfl; simp at h))

end ShortBound.Mid

end
end Conjectures.Erdos272
