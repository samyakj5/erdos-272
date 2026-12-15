module

public import LeanNext.LargeHeight
public import Conjectures.Erdos272.DescentExact

/-!
Local charges for the first descent of Proposition lg:high,
paper/tex/large.tex. Separate the two-omission and three-or-more
cases before estimating the denominator deficit. Validate both
polynomial rates against the exact totient sums through size 299.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightRate
open Finset TriplePrice LargeHeight
open GapCount (A)
open TotientTail (grids)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {X P : Block} {m h j r a : ℕ}

/-- The last j-gap grids can cost less than r because even the
interval contains only m−j of them. -/
def value (m r a : ℕ) := ∑ j ∈ Ico a m, j.totient * min r (m-j)

theorem charged (hp : Longest X P) (gap : P.card+r ≤ X.card)
    (beginAt : 2 ≤ a) (half : X.card < 2*a)
    (span : 2*X.card ≤ 3*a ∨ 2*X.card ≤ 2*a+P.card) :
    value X.card r a ≤ (privateSet X).card := by
  have sub : Ico a X.card ⊆ Ico 2 X.card := by
    intro i hi
    obtain ⟨lo,top⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨by omega,top⟩
  rw [Denominator.private_eq]
  unfold value
  refine le_trans ?_ (sum_le_sum_of_subset
    (f := fun i => i.totient * (A X.card i - (grids X i).card)) sub)
  apply sum_le_sum
  intro i hi
  obtain ⟨lo,top⟩ := mem_Ico.mp hi
  have cost := deficit hp (by omega : X.card < 2*i) top (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

def evaluate (m r a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => evaluate m r a i +
      PairRay.DescentArm.phi (PairRay.DescentArm.profile (a+i)) * min r (m-(a+i))

theorem evaluate_eq (m r : ℕ) (lo : 0 < a) (hi : a ≤ m) :
    evaluate m r a (m-a) = value m r a := by
  have aux (i : ℕ) : evaluate m r a i =
      ∑ j ∈ Ico a (a+i), j.totient * min r (m-j) := by
    induction i with
    | zero => simp [evaluate]
    | succ i ih =>
      rw [evaluate,← Nat.add_assoc,sum_Ico_succ_top (by omega),ih,
        (PairRay.DescentArm.exact_profile (by omega : 0 < a+i)).phi_eq]
  rw [aux,Nat.add_sub_of_le hi,value]

def low (m : ℕ) := 57*((m-2)*(m-2))/250
def high (m : ℕ) := 11*((m-2)*(m-2))/25

def test (m : ℕ) : Bool :=
  let a := (m+2)/2
  let b := (m+3)/2
  let c := (2*m+2)/3
  decide (low m ≤ evaluate m 1 a (m-a)) &&
    (decide (high m ≤ evaluate m 2 b (m-b)) &&
      (decide (high m ≤ evaluate m 3 c (m-c)) &&
        decide (high m ≤ UnequalHigh.pairCount (m-1)-(m-1))))

section
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
private theorem row1 : scan (fun i => test (30+i)) 70 = true := by decide +kernel
private theorem row2 : scan (fun i => test (100+i)) 60 = true := by decide +kernel
private theorem row3 : scan (fun i => test (160+i)) 50 = true := by decide +kernel
private theorem row4 : scan (fun i => test (210+i)) 45 = true := by decide +kernel
private theorem row5 : scan (fun i => test (255+i)) 45 = true := by decide +kernel
end

theorem rates (hm : 30 ≤ m) (top : m ≤ 299) :
    low m ≤ value m 1 ((m+2)/2) ∧ high m ≤ value m 2 ((m+3)/2) ∧
    high m ≤ value m 3 ((2*m+2)/3) ∧ high m ≤ (m-1).choose 2-(m-1) := by
  have ok : test m = true := by
    by_cases a : m < 100
    · exact scan_block (f := test) (start := 30) (len := 70) row1 hm a
    by_cases b : m < 160
    · exact scan_block (f := test) (start := 100) (len := 60) row2 (by omega) b
    by_cases c : m < 210
    · exact scan_block (f := test) (start := 160) (len := 50) row3 (by omega) c
    by_cases d : m < 255
    · exact scan_block (f := test) (start := 210) (len := 45) row4 (by omega) d
    exact scan_block (f := test) (start := 255) (len := 45) row5 (by omega) (by omega)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,UnequalHigh.pair_eq] at ok
  rw [evaluate_eq (a := (m+2)/2) m 1 (by omega) (by omega),
    evaluate_eq (a := (m+3)/2) m 2 (by omega) (by omega),
    evaluate_eq (a := (2*m+2)/3) m 3 (by omega) (by omega)] at ok
  exact ok

theorem low_mono (le : h ≤ m) : low h ≤ low m := by
  have s := Nat.sub_le_sub_right le 2
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul s s))

theorem high_mono (le : h ≤ m) : high h ≤ high m := by
  have s := Nat.sub_le_sub_right le 2
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul s s))

theorem ordered (m : ℕ) : low m ≤ high m := by
  unfold low high
  omega

theorem one (hp : Longest X P) (gap : X.card = P.card+1)
    (size : 30 ≤ h) (lo : h ≤ X.card) (top : X.card ≤ 299) :
    low h ≤ (privateSet X).card := by
  have paid := rates (size.trans lo) top
  exact (low_mono lo).trans (paid.1.trans
    (charged hp (by omega) (by omega) (by omega) (.inr (by omega))))

theorem more (hp : Longest X P) (gap : P.card+2 ≤ X.card)
    (size : 30 ≤ h) (lo : h ≤ X.card) (top : X.card ≤ 299) :
    high h ≤ (privateSet X).card := by
  have paid := rates (size.trans lo) top
  refine (high_mono lo).trans ?_
  by_cases two : X.card = P.card+2
  · exact paid.2.1.trans (charged hp gap (by omega) (by omega) (.inr (by omega)))
  exact paid.2.2.1.trans (charged hp (by omega) (by omega) (by omega) (.inl (by omega)))

end
end Conjectures.Erdos272.Middle.LargeHeightRate
