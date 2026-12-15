module

public import LeanNext.StarTiesBase
public import LeanNext.StarGapExtraTrue
public import LeanNext.StarExtraCharge

/-! The exact root test for exceptional flags. The left arm has
width at most floor((n-m-P)/d) simultaneously for every step. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarTies
open Finset ReserveGrid PairAggregate
open StarExtraPivot (first first_eq)
open scoped Classical
noncomputable section

variable {n m g A P d : ℕ} {c x y p : ℤ} {B : Finset ℕ}

def charge (n m g A P d : ℕ) :=
  StarGapExtra.trueFee 140 ((n-1)/d) ((n-m-P)/d) ((n-1)/d) m
    (if d ∣ g then P/d else 0) (first P d) (first P d+StarWidths.gap g A d) (losses m)

def check (n m g A P : ℕ) :=
  decide ((StarRangeLow.total (charge n m g A P) n:ℤ) < target n m 140 1)

theorem check_sound (h : StarSaturated.Canonical n m g c x y)
    (ha : StarSaturated.lengthOn g x y = A) (hp : 1 ≤ p) (hx : c+p ≤ x)
    (limit : p ≤ (n:ℤ)-c-m+1) (top : n ≤ 175) (large : 3 ≤ m)
    (hg : 2 ≤ g) (size : 2 ≤ A)
    (ok : check n m g A p.toNat = true) : Paid n m g A ∅ c x y p := by
  refine paid_empty h ha hp hx limit (by decide : 100 ≤ 140)
    (charge n m g A p.toNat) ?_ (of_decide_eq_true ok)
  intro d hd _
  have w : (n-1)/d ≤ 174 := (Nat.div_le_self ..).trans (by omega)
  have l : (n-m-p.toNat)/d ≤ (n-1)/d := Nat.div_le_div_right (by omega)
  exact StarGapExtra.true_step (by decide : 100 ≤ 140) w l le_rfl large
    (StarExtraCharge.positive_reach (P := p.toNat) (by omega) hd)
    (StarExtraCharge.alternatives hg size hd)

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000

theorem ready22 : check 22 9 6 2 7 = true := by decide +kernel
theorem ready23a : check 23 11 6 2 7 = true := by decide +kernel
theorem ready23b : check 23 11 10 2 7 = true := by decide +kernel

end

theorem positive (h : StarSaturated.Canonical n m g c x y)
    (ha : StarSaturated.lengthOn g x y = A) (hp : 1 ≤ p)
    (limit : p ≤ (n:ℤ)-c-m+1) (hx : c+p ≤ x)
    (ok : Special n m g A p.toNat B) : Paid n m g A B c x y p := by
  obtain ⟨rfl,hA,hP,three⟩ := ok
  have num : n ≤ 175 ∧ 3 ≤ m ∧ 2 ≤ g := by omega
  refine check_sound h ha hp hx limit num.1 num.2.1 num.2.2 (by omega) ?_
  rw [hA,hP]
  rcases three with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩
  · exact ready22
  · exact ready23a
  exact ready23b

theorem referral (ok : ∀ P : ℕ, 1 ≤ P → P+m ≤ n → P+g*(A-1) ≤ n-1 →
    StarExtraPivot.Profile n m g A P B ∨ Special n m g A P B) : StarLow.Referral n m g A B := by
  intro c x y p grid len hp limit hx _
  have point := (mem_board.mp grid.point).1
  have last := grid.last
  have order := grid.order
  have span := StarSaturated.width grid
  rw [len] at span
  rcases ok p.toNat (by omega) (by omega) (by omega) with pass | pass
  · obtain ⟨rule,u,fee,price,weight,good,fixed,lines,cost⟩ := pass
    refine ⟨u,weight,fun d => (price d : ℤ),?_,?_⟩
    · exact fun d hd => StarExtraPivot.pivot good grid len hd hp hx (lines d hd)
    have sum := Int.ofNat_le.mpr (StarExtraPivot.bill_le good price)
    rw [Nat.cast_sum] at sum
    exact lt_of_le_of_lt (add_le_add (fixed c x y (c+p) grid len hx) sum) cost
  exact positive grid len hp limit hx pass

end
end Conjectures.Erdos272.Middle.StarTies
