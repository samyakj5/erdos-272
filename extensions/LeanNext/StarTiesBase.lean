module

public import LeanNext.StarTiesList

/-! From P ≤ n − c − m + 1 we have c − 1 ≤ n − m − P. This
uniform bound on the left arm retains an essential saving at step
seven in all three referrals. The right arm still uses full width. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarTies
open Finset ReserveGrid PairWindow PairPivot PairAggregate PairBlockers
open StarExtraPivot (first first_eq)
open scoped Classical BigOperators
noncomputable section

variable {n m g A u d cap : ℕ} {c x y P : ℤ}

def losses (m : ℕ) := StarExtraCells.count (StarExtraCells.free 1) m

def LineOK (n m g A u P d cap : ℕ) :=
  StarGapExtra.StepOK u ((n-1)/d) ((n-m-P)/d) ((n-1)/d) m
    (if d ∣ g then P/d else 0) (first P d) (first P d+StarWidths.gap g A d) (losses m) cap

theorem pivot (h : StarSaturated.Canonical n m g c x y)
    (ha : StarSaturated.lengthOn g x y = A) (hd : 0 < d) (hp : 1 ≤ P) (hx : c+P ≤ x)
    (limit : P ≤ (n:ℤ)-c-m+1)
    (step : LineOK n m g A u P.toNat d cap) :
    StarLow.PivotStep n m g d u c x y P ∅ (cap:ℤ) := by
  apply StarGapExtra.pivot_center (K := losses m) h ha hd hp hx
  · exact fun _ _ low high => StarExtraCells.count_ok low high (StarExtraCells.empty_ok d)
  rw [first_eq hd]
  have room := StarWidths.room h.point d
  have left : leftLimit c d ≤ (n-m-P.toNat)/d :=
    Nat.div_le_div_right (show (c-1).toNat ≤ n-m-P.toNat by omega)
  have right : rightLimit n c d ≤ (n-1)/d := by omega
  refine ⟨fun l r a b f => step.roots l r (a.trans left) b (f.trans right),?_⟩
  intro α p q β feas lower upper
  have big : Feasible m ((n-1)/d) α p q β (↑(first P.toNat d):ℤ) :=
    ⟨feas.pos,feas.lower,feas.reach,feas.middle,feas.upper,
      feas.bound.trans (Int.ofNat_le.mpr right),feas.firstSize,feas.lastSize⟩
  have price := step.windows α p q β big lower upper
  exact ⟨price.empty,fun l r a => price.visible l r (a.trans left)⟩

def Paid (n m g A : ℕ) (B : Finset ℕ) (c x y P : ℤ) : Prop :=
  ∃ u : ℕ, 100 ≤ u ∧ ∃ f : ℕ → ℤ,
    (∀ d ∈ live n B, StarLow.PivotStep n m g d u c x y P B (f d)) ∧
    StarLeaves.markedOverhead n m g u c x y (c+P) B + (∑ d ∈ live n B, f d) <
      target n m u (StarWidths.credit m g A)

theorem paid_empty (h : StarSaturated.Canonical n m g c x y)
    (ha : StarSaturated.lengthOn g x y = A) (hp : 1 ≤ P) (hx : c+P ≤ x)
    (limit : P ≤ (n:ℤ)-c-m+1)
    (hu : 100 ≤ u) (price : ℕ → ℕ)
    (steps : ∀ d, 1 ≤ d → d ≤ n → LineOK n m g A u P.toNat d (price d))
    (cost : (StarRangeLow.total price n:ℤ) < target n m u 1) :
    Paid n m g A ∅ c x y P := by
  refine ⟨u,hu,fun d => (price d : ℤ),?_,?_⟩
  · intro d hd
    obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hd).1
    exact pivot h ha a hp hx limit (steps d a b)
  have cap : blockedCap n m ∅ = 0 := by
    unfold blockedCap
    have eq : (Icc 1 n).filter (Blocked ∅) = ∅ := by
      ext d
      simp [Blocked]
    rw [eq,sum_empty]
  have zero : StarLeaves.markedOverhead n m g u c x y (c+P) ∅ = 0 := by
    rw [StarLeaves.markedOverhead,cap,Nat.zero_min]
    simp [quota,blockPool,Blocked]
  have all : live n ∅ = Icc 1 n := by simp [live,Blocked]
  rw [zero,zero_add,all,← Nat.cast_sum,← StarRangeLow.total_eq]
  exact cost.trans_le (StarSaturated.target_mono (le_max_left _ _) _ _ _)

end
end Conjectures.Erdos272.Middle.StarTies
