module

public import LeanNext.TripleWeighted

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal, eq:pairs-fee.
Reserve any initial segment of steps for separate geometric estimates.
The interpolation with the seven contacts uses the remaining steps. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleReserve
open Finset WorstPoint TripleEnd
open TripleSteps (distance)
open TripleWeighted (admissible score saved total_eq)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {W Y : Block} {c u : ℤ} {n d L m h g : ℕ} {f : ℕ → ℕ}

def loss (n : ℕ) (F : Family) (d : ℕ) :=
  stepCost (n-1) d - (longProgressions F 3 d).card

def deficit (n : ℕ) (F : Family) (h : ℕ) := ∑ d ∈ Icc 1 h, loss n F d

def Combined (n : ℕ) (F : Family) (h g : ℕ) : Prop :=
  (crooked F).card + (tiny F).card + g ≤ deficit n F h + (7*n-25)

private theorem interpolate {a b c s t : ℕ} (ab : a ≤ b) (ac : a ≤ c) (st : s ≤ t) :
    t*a+s*b ≤ t*b+s*c := by
  have one := Nat.mul_le_mul_left (t-s) ab
  have two := Nat.mul_le_mul_left s ac
  have ta := congrArg (fun j => j*a) (Nat.sub_add_cancel st)
  have tb := congrArg (fun j => j*b) (Nat.sub_add_cancel st)
  simp only [Nat.add_mul] at ta tb
  omega

theorem weighted (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : h ≤ (n-1)/2)
    (zero : ∀ d ∈ Icc 1 h, f d = 0) (fit : admissible n m L f) :
    m*((regular F).card + deficit n F h) + saved n f ≤ m*apCost n + 7*L := by
  obtain ⟨P,small,hit⟩ := TripleSteps.cover w r hh hk
  have each (d : ℕ) (hd : d ∈ Icc 1 ((n-1)/2)) :
      m*((longProgressions F 3 d).card + (if d ≤ h then loss n F d else 0)) + f d * stepCost (n-1) d ≤
        m*stepCost (n-1) d + ∑ e ∈ P, f d * TripleWidths.capacity n (distance e) d := by
    have pos : 0 < d := (mem_Icc.mp hd).1
    by_cases one : d ≤ h
    · have actual := TripleEnd.step_price w pos
      rw [ite_eq_left one,loss,Nat.add_sub_of_le actual,zero d (mem_Icc.mpr ⟨pos,one⟩),
        zero_mul,add_zero]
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
  have short : (∑ d ∈ Icc 1 ((n-1)/2), if d ≤ h then loss n F d else 0) = deficit n F h := by
    have eq : ((Icc 1 ((n-1)/2)).filter (· ≤ h)) = Icc 1 h := by
      ext d
      simp only [mem_filter,mem_Icc]
      omega
    rw [← sum_filter,eq,deficit]
  rw [sum_add_distrib,short] at totalRows
  have reg := Nat.mul_le_mul_left m (Nat.add_le_add_right (TripleSteps.by_step w) (deficit n F h))
  rw [apCost,prefix_eq,saved,total_eq]
  omega

def pass (n h g m L : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ d ∈ Icc 1 h, f d = 0) ∧ admissible n m L f ∧
  m*(apCost n + (7*n-25)) + 7*L < m*((n*(n-1))/2+2+(n-1)/4+g) + saved n f

instance (n h g m L : ℕ) (f : ℕ → ℕ) : Decidable (pass n h g m L f) := by
  unfold pass admissible
  infer_instance

theorem from_test (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : h ≤ (n-1)/2) (hc : Combined n F h g)
    (ok : pass n h g m L f) : F.card ≤ szabo n := by
  have pay := weighted w r hh hk hn ok.1 ok.2.1
  have split := split_regular F
  have whole : F.card + g ≤ (regular F).card + deficit n F h + (7*n-25) := by
    unfold Combined at hc
    omega
  have compare := ok.2.2
  have exactBase : szabo n + 1 = (n*(n-1))/2+2+(n-1)/4 := by
    rw [szabo,base,Nat.choose_two_right]
    omega
  by_contra! more
  have exceed := Nat.mul_le_mul_left m
    ((Nat.add_le_add_right (show szabo n + 1 ≤ F.card from more) g).trans whole)
  rw [exactBase,Nat.mul_add m ((regular F).card+deficit n F h)] at exceed
  rw [Nat.mul_add m (apCost n)] at compare
  omega

end
end Conjectures.Erdos272.Middle.TripleReserve
