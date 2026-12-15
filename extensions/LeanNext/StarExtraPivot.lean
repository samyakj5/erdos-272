module

public import LeanNext.StarExtraCells
public import LeanNext.StarGapExtraBase
public import LeanNext.StarRangeLow

/-!
paper/tex/pairs.tex, Proposition pairs-pre and the true-reach
refinement of (eq:pairs-window). For each possible largest start P
use the same P in all step comparisons. A row can choose an arbitrary
integer multiplier at least 100. Its executable sum can omit any
proved blocked steps and count any safe set of noncredited cells.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarExtraPivot
open Finset ReserveGrid PairAggregate PairPivot
open scoped Classical BigOperators
noncomputable section

variable {n m g A d P u cap : ℕ} {B : Finset ℕ} {f : ℕ → ℕ}

structure Rule where
  skipStep : ℕ → Bool
  clear : ℕ → ℕ → Bool

def Valid (rule : Rule) (n : ℕ) (B : Finset ℕ) : Prop :=
  ∀ d ∈ live n B, rule.skipStep d = false ∧
    ∀ t, rule.clear d t = true → ¬ Blocked B (d*t)

/-- No omitted steps. Either the blocker list is empty or the
coprime-to-g/d test certifies the additional short-cell losses. -/
def blank (g : ℕ) (empty : Bool) : Rule :=
  ⟨fun _ => false,fun d => if empty then StarExtraCells.free 1
    else if d ∣ g then StarExtraCells.free (g/d) else fun _ => false⟩

theorem blank_valid (dom : StarLow.Domain n m g A B) {empty : Bool}
    (none : empty = true → B = ∅) : Valid (blank g empty) n B := by
  intro d hd
  refine ⟨rfl,?_⟩
  cases empty
  · by_cases dv : d ∣ g
    · simpa [blank,dv] using StarExtraCells.free_ok dom hd dv
    simp [blank,dv]
  rw [none rfl]
  exact StarExtraCells.empty_ok d

def listed (L : List ℕ) : Rule :=
  ⟨fun d => L.any (fun i => decide (i ∣ d)),
   fun d t => L.all (fun i => decide (¬ i ∣ d*t))⟩

theorem listed_valid (L : List ℕ) (n : ℕ) : Valid (listed L) n L.toFinset := by
  intro d hd
  have no := (mem_filter.mp hd).2
  constructor
  · cases h : (listed L).skipStep d with
    | false => rfl
    | true =>
      change L.any (fun i => decide (i ∣ d)) = true at h
      obtain ⟨i,hi,dv⟩ := List.any_eq_true.mp h
      exact (no ⟨i,List.mem_toFinset.mpr hi,of_decide_eq_true dv⟩).elim
  rintro t ht ⟨i,hi,dv⟩
  change L.all (fun i => decide (¬ i ∣ d*t)) = true at ht
  exact (of_decide_eq_true (List.all_eq_true.mp ht i (List.mem_toFinset.mp hi))) dv

variable {rule : Rule}

def bill (rule : Rule) (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  StarRangeLow.total (fun d => if rule.skipStep d then 0 else f d) n

theorem bill_le (good : Valid rule n B) (f : ℕ → ℕ) :
    (∑ d ∈ live n B, f d) ≤ bill rule n f := by
  let cost := fun i => if rule.skipStep i then 0 else f i
  have eq : (∑ d ∈ live n B, f d) = ∑ d ∈ live n B, cost d := by
    refine sum_congr rfl fun d hd => ?_
    simp [cost,(good d hd).1]
  rw [eq,bill,StarRangeLow.total_eq]
  exact sum_le_sum_of_subset (filter_subset ..)

def first (P d : ℕ) := (P+d-1)/d

theorem first_eq {p : ℤ} (hd : 0 < d) : (reach p d).toNat = first p.toNat d := by
  have compare (k : ℕ) : (reach p d).toNat ≤ k ↔ first p.toNat d ≤ k := by
    have le := reach_le (P := p) (x := (k:ℤ)) hd
    rw [← Nat.cast_mul] at le
    have div : (p.toNat+d-1)/d < k+1 ↔ p.toNat+d-1 < (k+1)*d :=
      Nat.div_lt_iff_lt_mul hd
    rw [Nat.add_mul,Nat.one_mul,mul_comm k d] at div
    unfold first
    omega
  exact le_antisymm ((compare _).mpr le_rfl) ((compare _).mp le_rfl)

def line (rule : Rule) (n m g A P d u cap : ℕ) :=
  let w := (n-1)/d
  let t := first P d
  StarGapExtra.StepOK u w w w m (if d ∣ g then P/d else 0) t
    (t + StarWidths.gap g A d) (StarExtraCells.count (rule.clear d) m) cap

theorem pivot {p c x y : ℤ} (good : Valid rule n B)
    (grid : StarSaturated.Canonical n m g c x y) (len : StarSaturated.lengthOn g x y = A)
    (hd : d ∈ live n B) (hp : 1 ≤ p) (hx : c+p ≤ x)
    (check : line rule n m g A p.toNat d u cap) :
    StarLow.PivotStep n m g d u c x y p B (cap:ℤ) := by
  have pos := (mem_Icc.mp (mem_filter.mp hd).1).1
  apply StarGapExtra.pivot (K := StarExtraCells.count (rule.clear d) m)
    grid len pos hp hx
  · exact fun _ _ low high => StarExtraCells.count_ok low high (good _ hd).2
  rw [first_eq pos]
  exact check

/-- The budget is compared in signed arithmetic, so a negative fixed
bound may also be used. -/
def paid (n m g A u : ℕ) (fee : ℤ) (cost : ℕ) : Prop :=
  fee + (cost : ℤ) < target n m u (StarWidths.credit m g A)

def Profile (n m g A P : ℕ) (B : Finset ℕ) : Prop :=
  ∃ (rule : Rule) (u : ℕ) (fee : ℤ) (f : ℕ → ℕ), 100 ≤ u ∧
    Valid rule n B ∧ StarLow.Fixed n m g A u B fee ∧
    (∀ d ∈ live n B, line rule n m g A P d u (f d)) ∧
    paid n m g A u fee (bill rule n f)

theorem referral (ok : ∀ P : ℕ, 1 ≤ P → P+m ≤ n → P+g*(A-1) ≤ n-1 →
    Profile n m g A P B) : StarLow.Referral n m g A B := by
  intro c x y p grid len hp limit hx _
  have point := (mem_board.mp grid.point).1
  have last := grid.last
  have order := grid.order
  have span := StarSaturated.width grid
  rw [len] at span
  obtain ⟨rule,u,fee,price,weight,good,fixed,lines,cost⟩ :=
    ok p.toNat (by omega) (by omega) (by omega)
  refine ⟨u,weight,fun d => (price d : ℤ),?_,?_⟩
  · exact fun d hd => pivot good grid len hd hp hx (lines d hd)
  have sum := Int.ofNat_le.mpr (bill_le good price)
  rw [Nat.cast_sum] at sum
  exact lt_of_le_of_lt (add_le_add (fixed c x y (c+p) grid len hx) sum) cost

end
end Conjectures.Erdos272.Middle.StarExtraPivot
