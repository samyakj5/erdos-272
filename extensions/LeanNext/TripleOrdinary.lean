module

public import LeanNext.TripleWeighted

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal, eq:pairs-fee.
Keep all savings from the ordinary intervals while using the
weighted covering-pair estimate at the remaining steps. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleOrdinary
open Finset WorstPoint TripleEnd
open TripleSteps (distance)
open TripleWeighted (admissible score saved total_eq)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {W Y : Block} {c u : ℤ} {n d L m : ℕ} {f : ℕ → ℕ}

def deficit (n : ℕ) (F : Family) := stepCost (n-1) 1 - (ordinary F).card
def budget (n : ℕ) := 6*n - n/2

def Combined (n : ℕ) (F : Family) : Prop :=
  (ordinary F).card + (crooked F).card + (tiny F).card ≤ stepCost (n-1) 1 + budget n

private theorem interpolate {a b c s t : ℕ} (ab : a ≤ b) (ac : a ≤ c) (st : s ≤ t) :
    t*a+s*b ≤ t*b+s*c := by
  have one := Nat.mul_le_mul_left (t-s) ab
  have two := Nat.mul_le_mul_left s ac
  have ta := congrArg (fun j => j*a) (Nat.sub_add_cancel st)
  have tb := congrArg (fun j => j*b) (Nat.sub_add_cancel st)
  simp only [Nat.add_mul] at ta tb
  omega

theorem weighted (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 3 ≤ n)
    (zero : f 1 = 0) (fit : admissible n m L f) :
    m*((regular F).card + deficit n F) + saved n f ≤ m*apCost n + 7*L := by
  obtain ⟨P,small,hit⟩ := TripleSteps.cover w r hh hk
  have each (d : ℕ) (hd : d ∈ Icc 1 ((n-1)/2)) :
      m*((longProgressions F 3 d).card + (if d = 1 then deficit n F else 0)) + f d * stepCost (n-1) d ≤
        m*stepCost (n-1) d + ∑ e ∈ P, f d * TripleWidths.capacity n (distance e) d := by
    have pos : 0 < d := (mem_Icc.mp hd).1
    by_cases one : d = 1
    · subst d
      have same : longProgressions F 3 1 = ordinary F := by
        exact filter_true_of_mem (fun _ hs => (mem_regular.mp (mem_byStep.mp hs).1).2.2)
      have actual := TripleEnd.step_price w (d := 1) (by decide)
      rw [same] at actual
      rw [same,ite_eq_left rfl,deficit,Nat.add_sub_of_le actual,zero,zero_mul,add_zero]
      exact Nat.le_add_right _ _
    rw [ite_eq_right one,add_zero,← mul_sum]
    refine interpolate (TripleEnd.step_price w pos) ?_ (fit.1 d hd)
    refine le_trans (count_cover (B := P) (TripleWidths.rows F d) ?_) ?_
    · intro S hs
      obtain ⟨p,hp,inc⟩ := hit S (step_sub Subset.rfl d (mem_filter.mp hs).1)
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
      f d * TripleWidths.capacity n (distance e) d) ≤ 7*L := by
    calc
      _ ≤ ∑ _e ∈ P, L := sum_le_sum (fun e _ => price (distance e))
      _ = P.card*L := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right L small
  have one : 1 ∈ Icc 1 ((n-1)/2) := mem_Icc.mpr (by omega)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left one] at totalRows
  have reg := Nat.mul_le_mul_left m (Nat.add_le_add_right (TripleSteps.by_step w) (deficit n F))
  rw [apCost,prefix_eq,saved,total_eq]
  omega

def pass (n m L : ℕ) (f : ℕ → ℕ) : Prop :=
  f 1 = 0 ∧ admissible n m L f ∧
  m*(apCost n + budget n) + 7*L < m*((n*(n-1))/2+2+(n-1)/4) + saved n f

instance (n m L : ℕ) (f : ℕ → ℕ) : Decidable (pass n m L f) := by
  unfold pass admissible
  infer_instance

theorem from_test (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 3 ≤ n) (hc : Combined n F)
    (ok : pass n m L f) : F.card ≤ szabo n := by
  have pay := weighted w r hh hk hn ok.1 ok.2.1
  have split := split_regular F
  have whole : F.card ≤ (regular F).card + deficit n F + budget n := by
    unfold Combined at hc
    unfold deficit
    omega
  have compare := ok.2.2
  have exactBase : szabo n + 1 = (n*(n-1))/2+2+(n-1)/4 := by
    rw [szabo,base,Nat.choose_two_right]
    omega
  by_contra! more
  have exceed := Nat.mul_le_mul_left m
    ((show szabo n + 1 ≤ F.card from more).trans whole)
  rw [exactBase,Nat.mul_add m ((regular F).card+deficit n F)] at exceed
  rw [Nat.mul_add m (apCost n)] at compare
  omega

end
end Conjectures.Erdos272.Middle.TripleOrdinary
