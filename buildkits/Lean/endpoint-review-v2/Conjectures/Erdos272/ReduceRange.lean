module

public import Conjectures.Erdos272.ReduceEntries

/-! Soundness of the finite tables, including the separate count through one root. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Mid
open Holes
variable {a : ℤ} {H r Δ X low τ : ℕ} {C : ℕ → ℕ} {b₀ : Policy}

def Covers (b : Policy) (k H : ℕ) := ∃ rows : List Step, valid b k H 251000 rows = true

def Table (b : Policy) := ∀ h : ℕ, 2 ≤ h → 25*h ≤ b.M → ∃ k H, k ≤ h ∧ h ≤ H ∧ Covers b k H

theorem ceiling (hn : 2000 ≤ n) (A : Family) :
    deficit n A*unit ≤ 4*251000*n^2 := by
  apply (Nat.mul_le_mul_right unit (show deficit n A ≤ (n+1)^2 from Nat.sub_le ..)).trans
  unfold unit
  nlinarith only [hn,Nat.mul_le_mul_right n hn]

theorem Inputs.finish (l : Inputs b₀ n h A G a) (ht : Table b₀)
    (hs : 25*h ≤ n) (hh : 2 ≤ h) (hp : 40000 ≤ b₀.cap) :
    4*G.card*unit + 4*(if b₀.lone then h*n else 0)*unit ≤
      4*b₀.cap*n^2 + deficit n A*unit := by
  obtain ⟨k,H,hk,hH,hc⟩ := ht h hh (hs.trans l.boardHi)
  obtain ⟨rows,hr⟩ := hc
  obtain ⟨j,hj,hj'⟩ := l.rows (ceiling (l.start.trans l.boardLo) A) hk hH hr
  have h₁ : reserveRoot b₀ H ≤ 40000 := by
    unfold reserveRoot
    split
    · exact min_le_left ..
    omega
  have hn : 0 < b₀.N := by have := l.start; omega
  have h₂ : (if b₀.lone then h*n else 0)*unit ≤ reserveRoot b₀ H*n^2 := by
    unfold reserveRoot
    split
    · have h0 : h*unit ≤ 40000*n := by unfold unit; omega
      have hv := (Nat.mul_le_mul_right unit hH).trans
        ((up_ge hn).trans (Nat.mul_le_mul_left _ l.boardLo))
      have hw : h*unit ≤ min 40000 (up (H*unit) b₀.N)*n := by
        rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
        exact le_min h0 hv
      nlinarith only [Nat.mul_le_mul_right n hw]
    simp
  have h₃ : room b₀ H j + reserveRoot b₀ H = b₀.cap + j := by unfold room; omega
  nlinarith only [hj,hj',h₂,congrArg (fun m => m*n^2) h₃]

end ShortBound.Mid

end
end Conjectures.Erdos272
