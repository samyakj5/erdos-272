module

public import Conjectures.Erdos272.FuseSelect

/-! Increasing a price preserves the discounted sum over disjoint step pairs. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Fuse
open Spark
variable {n N M k H s d j u Δ lo hi L C P Q v t r g w X Y b q A B a code : ℕ}


variable {f h : ℕ → ℕ}

theorem running_le (hfh : ∀ i, f i ≤ h i) : running f n ≤ running h n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [running,running]
    exact Nat.add_le_add ih (hfh n)

theorem rebates (hfh : ∀ i, f i ≤ h i) (hn : 6 ≤ n)
    (U V : Bool) (a b : ℕ) :
    running f n -
      ((bif U then f 0+f 1-a else 0)+(bif V then f 2+f 5-b else 0)) ≤
    running h n -
      ((bif U then h 0+h 1-a else 0)+(bif V then h 2+h 5-b else 0)) := by
  let C := (bif U then f 0+f 1-a else 0)+(bif V then f 2+f 5-b else 0)
  let D := (bif U then h 0+h 1-a else 0)+(bif V then h 2+h 5-b else 0)
  suffices running f n + D ≤ running h n + C by
    dsimp [C,D] at this
    omega
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ :
        f 0 ≤ h 0 ∧ f 1 ≤ h 1 ∧ f 2 ≤ h 2 ∧ f 3 ≤ h 3 ∧ f 4 ≤ h 4 ∧ f 5 ≤ h 5 :=
      ⟨hfh 0,hfh 1,hfh 2,hfh 3,hfh 4,hfh 5⟩
    cases U <;> cases V <;> simp only [running,C,D,Bool.cond_true,Bool.cond_false] <;> omega
  | succ n _ ih =>
    rw [running,running]
    have := hfh n
    omega

end ShortBound.Fuse
end
end Conjectures.Erdos272
