module

public import LeanNext.TripleTolls

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal and eq:pairs-fee.
Use only the contacts still available after removing the short
ones, and preserve all the deficits through step six. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleTariff
open Finset WorstPoint TripleEnd
open TripleSteps (distance)
open TripleWeighted (admissible score saved total_eq)
open TripleReserve (Combined deficit loss)
open TripleTolls (Large)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {W : Block} {c : ℤ} {n d L m h g j : ℕ} {f : ℕ → ℕ}
variable {P : Pool}

private theorem interpolate {a b c s t : ℕ} (ab : a ≤ b) (ac : a ≤ c) (st : s ≤ t) :
    t*a+s*b ≤ t*b+s*c := by
  have one := Nat.mul_le_mul_left (t-s) ab
  have two := Nat.mul_le_mul_left s ac
  have ta := congrArg (fun j => j*a) (Nat.sub_add_cancel st)
  have tb := congrArg (fun j => j*b) (Nat.sub_add_cancel st)
  simp only [Nat.add_mul] at ta tb
  omega

theorem weighted (w : Witness F n c W) (hn : 6 ≤ (n-1)/2)
    (small : P.card ≤ j) (hit : Large F P)
    (zero : ∀ d ∈ Icc 1 6, f d = 0) (fit : admissible n m L f) :
    m*((regular F).card + deficit n F 6) + saved n f ≤ m*apCost n + j*L := by
  have each (d : ℕ) (hd : d ∈ Icc 1 ((n-1)/2)) :
      m*((longProgressions F 3 d).card + (if d ≤ 6 then loss n F d else 0)) + f d * stepCost (n-1) d ≤
        m*stepCost (n-1) d + ∑ e ∈ P, f d * TripleWidths.capacity n (distance e) d := by
    have pos : 0 < d := (mem_Icc.mp hd).1
    by_cases one : d ≤ 6
    · have actual := TripleEnd.step_price w pos
      rw [ite_eq_left one,loss,Nat.add_sub_of_le actual,zero d (mem_Icc.mpr ⟨pos,one⟩),
        zero_mul,add_zero]
      exact Nat.le_add_right _ _
    rw [ite_eq_right one,add_zero,← mul_sum]
    refine interpolate (TripleEnd.step_price w pos) ?_ (fit.1 d hd)
    refine le_trans (count_cover (B := P) (TripleWidths.rows F d) ?_) ?_
    · intro S hs
      obtain ⟨p,hp,inc⟩ := hit d (by omega) S hs
      exact ⟨p,hp,mem_filter.mpr ⟨hs,inc⟩⟩
    exact sum_le_sum (fun e _ => TripleWidths.cap w pos e)
  have totalRows := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_comm] at totalRows
  have price (g : ℕ) : (∑ d ∈ Icc 1 ((n-1)/2), f d * TripleWidths.capacity n g d) ≤ L := by
    by_cases good : 0 < g ∧ g ≤ n-1
    · have term := fit.2 g (mem_Icc.mpr good)
      rwa [score,total_eq] at term
    have off (d : ℕ) : ¬ (0 < g ∧ g ≤ n-1 ∧ d ∣ g) :=
      fun h => good ⟨h.1,h.2.1⟩
    simp [TripleWidths.capacity,off]
  have spent : (∑ e ∈ P, ∑ d ∈ Icc 1 ((n-1)/2),
      f d * TripleWidths.capacity n (distance e) d) ≤ j*L := by
    calc
      _ ≤ ∑ _e ∈ P, L := sum_le_sum (fun e _ => price (distance e))
      _ = P.card*L := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right L small
  have short : (∑ d ∈ Icc 1 ((n-1)/2), if d ≤ 6 then loss n F d else 0) = deficit n F 6 := by
    have eq : ((Icc 1 ((n-1)/2)).filter (· ≤ 6)) = Icc 1 6 := by
      ext d
      simp only [mem_filter,mem_Icc]
      omega
    rw [← sum_filter,eq,deficit]
  rw [sum_add_distrib,short] at totalRows
  have reg := Nat.mul_le_mul_left m (Nat.add_le_add_right (TripleSteps.by_step w) (deficit n F 6))
  rw [apCost,prefix_eq,saved,total_eq]
  omega

def pass (n j g m L : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ d ∈ Icc 1 6, f d = 0) ∧ admissible n m L f ∧
  m*(apCost n + (7*n-25)) + j*L < m*((n*(n-1))/2+2+(n-1)/4+g) + saved n f

instance (n j g m L : ℕ) (f : ℕ → ℕ) : Decidable (pass n j g m L f) := by
  unfold pass admissible
  infer_instance

theorem from_test (w : Witness F n c W) (hn : 6 ≤ (n-1)/2)
    (small : P.card ≤ j) (hit : Large F P)
    (hc : Combined n F 6 g)
    (ok : pass n j g m L f) : F.card ≤ szabo n := by
  have pay := weighted w hn small hit ok.1 ok.2.1
  have split := split_regular F
  have whole : F.card + g ≤ (regular F).card + deficit n F 6 + (7*n-25) := by
    unfold Combined at hc
    omega
  have compare := ok.2.2
  have exactBase : szabo n + 1 = (n*(n-1))/2+2+(n-1)/4 := by
    rw [szabo,base,Nat.choose_two_right]
    omega
  by_contra! more
  have exceed := Nat.mul_le_mul_left m
    ((Nat.add_le_add_right (show szabo n + 1 ≤ F.card from more) g).trans whole)
  rw [exactBase,Nat.mul_add m ((regular F).card+deficit n F 6)] at exceed
  rw [Nat.mul_add m (apCost n)] at compare
  omega

end
end Conjectures.Erdos272.Middle.TripleTariff
