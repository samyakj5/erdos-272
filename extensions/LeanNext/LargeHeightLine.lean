module

public import LeanNext.LargeHeightCap

/-!
Proposition lg:high and equation lg:lines of paper/tex/large.tex.
A supporting line valid simultaneously for every ordinary count.
For any multiplier s the worst width is s+3. In particular one may
choose s after proving the lower bound on avoiders, without iterating
the ordinary estimate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightLine
open Finset Holes TriplePrice WorstPoint IntervalCells
open HighTariff (m0)
open scoped BigOperators Classical
noncomputable section

variable {s w z n : ℕ} {F : Family}

private theorem rise (hw : 3 ≤ w) : 2*m0 w + (w+1) ≤ 2*m0 (w+1) := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k : ℕ, w = 2*k ∨ w = 2*k+1 := ⟨w/2,by omega⟩
  · unfold m0
    rw [show (2*k+1+1)^2 = 4*(k*k+2*k+1) by ring,
      show (2*k+1)^2 = 4*(k*k+k)+1 by ring]
    have := Nat.mul_le_mul (by omega : 2 ≤ k) (by omega : 2 ≤ k)
    omega
  unfold m0
  rw [show (2*k+1+1+1)^2 = 4*(k*k+3*k+2)+1 by ring,
    show (2*k+1+1)^2 = 4*(k*k+2*k+1) by ring]
  have := Nat.mul_le_mul (by omega : 1 ≤ k) (by omega : 1 ≤ k)
  omega

private theorem before (hw : w ≤ s+1) :
    s*m0 w + w.choose 2 ≤ s*m0 (w+1) := by
  by_cases small : w < 3
  · obtain rfl|rfl|rfl : w = 0 ∨ w = 1 ∨ w = 2 := by omega
    · change s*0+0 ≤ s*0; omega
    · change s*0+0 ≤ s*0; omega
    · change s*0+1 ≤ s*1; omega
  have width := rise (by omega : 3 ≤ w)
  have eq := UnequalHigh.pair_eq w
  unfold UnequalHigh.pairCount at eq
  have ww := Nat.mul_le_mul_left w (by omega : 1 ≤ w)
  nlinarith only [Nat.mul_le_mul_left s width,
    Nat.mul_le_mul_right w hw,Nat.zero_le s,show 2*w.choose 2 + w ≤ w*w by omega]

private theorem terminal (s : ℕ) :
    s*m0 (s+2) + (s+2).choose 2 ≤ s*m0 (s+3) + 1 := by
  by_cases zero : s = 0
  · subst s; decide
  have width := rise (by omega : 3 ≤ s+2)
  have eq := UnequalHigh.pair_eq (s+2)
  unfold UnequalHigh.pairCount at eq
  have ww := Nat.mul_le_mul_left (s+2) (by omega : 1 ≤ s+2)
  nlinarith only [Nat.mul_le_mul_left s width,
    show 2*(s+2).choose 2 + (s+2) ≤ (s+2)*(s+2) by omega]

private theorem climb (h : w ≤ z) (hz : z ≤ s+2) :
    s*m0 w + z.choose 3 ≤ s*m0 z + w.choose 3 := by
  induction z, h using Nat.le_induction with
  | base => exact le_rfl
  | succ z hw ih =>
    have prior := ih (by omega)
    have jump := before (by omega : z ≤ s+1)
    rw [show (z+1).choose 3 = z.choose 2 + z.choose 3 from Nat.choose_succ_succ z 2]
    omega

theorem width (w s : ℕ) :
    s*m0 w + (w-s).choose 3 + (s+3).choose 3 ≤
      s*m0 (s+3) + 1 + w.choose 3 := by
  by_cases big : s+3 ≤ w
  · exact HighTariff.monotone_width big
  have up := climb (by omega : w ≤ s+2) (by omega : s+2 ≤ s+2)
  have last := terminal s
  have zero : (w-s).choose 3 = 0 := by
    obtain h|h|h : w-s = 0 ∨ w-s = 1 ∨ w-s = 2 := by omega
    all_goals rw [h]; decide
  rw [zero,
    show (s+3).choose 3 = (s+2).choose 2 + (s+2).choose 3 from Nat.choose_succ_succ (s+2) 2]
  omega

theorem line (hf : Good F) (hb : Inside n F) (s : ℕ) :
    (∑ X ∈ F, (privateSet X).card) + s*(ordinary F).card + (s+3).choose 3 ≤
      n.choose 3 + s*m0 (s+3) + 1 := by
  by_cases nonempty : (ordinary F).Nonempty
  case neg =>
    have start := width 0 s
    have ev : m0 0 = 0 := by decide
    rw [ev,mul_zero,Nat.sub_eq_zero_of_le (Nat.zero_le s),
      show (0 : ℕ).choose 3 = 0 by decide] at start
    have bound := HighTariff.fallback hf hb
    rw [not_nonempty_iff_eq_empty.mp nonempty,card_empty,mul_zero]
    omega
  have sub : ordinary F ⊆ F := step_sub (A := regular F) Subset.rfl 1
  have straight : ∀ I ∈ ordinary F, Line I 1 :=
    fun _ hi => byStep_line (F := F) Subset.rfl hi
  obtain ⟨p,hp⟩ := atlas_of hf hb sub straight
  have large : ∀ I ∈ ordinary F, 3 ≤ I.card :=
    fun _ hi => (mem_regular.mp (mem_byStep.mp hi).1).2.2
  have miss := HighTariff.private_missing hf hb sub (fun I hi => (straight I hi).ap)
  have bill := HighTariff.tariff hp nonempty large s
  have cap := width (region (ordinary F)).card s
  omega

end
end Conjectures.Erdos272.Middle.LargeHeightLine
