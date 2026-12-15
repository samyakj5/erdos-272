module

public import LeanNext.StarLow

/-!
The location of the pivot imposes separate restrictions on the two
inner endpoints. Even after allowing all centers, the first endpoint
is at most the floor of the pivot offset in step units. The second is
at least the corresponding ceiling plus the span of the marked row.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarGapExtra
open Finset ReserveGrid PairCells PairWindow PairPivot
noncomputable section

structure StepOK (u w L R m i t j : ℕ) (K : ℕ → ℕ → ℕ) (cap : ℕ) : Prop where
  roots : ∀ l r : ℕ, l ≤ L → t ≤ r → r ≤ R → l+r ≤ w →
    StarLow.root u w l r (t:ℤ) ≤ (cap:ℤ)
  windows : ∀ α p q β : ℤ, Feasible m R α p q β (t:ℤ) → p ≤ (i:ℤ) → (j:ℤ) ≤ q →
    StarLow.WindowPrice u w L m (K p.toNat q.toNat) α p q β t cap

variable {n g d A u w L R m i t j cap : ℕ} {K : ℕ → ℕ → ℕ}
  {B : Finset ℕ} {c x y P p : ℤ}

theorem StepOK.restrict (ok : StepOK u w w w m i t j K cap) (hl : L ≤ w) (hr : R ≤ w) :
    StepOK u w L R m i t j K cap := by
  refine ⟨fun l r a b f => ok.roots l r (a.trans hl) b (f.trans hr),?_⟩
  intro α p q β feas lower upper
  have big : Feasible m w α p q β (t:ℤ) :=
    ⟨feas.pos,feas.lower,feas.reach,feas.middle,feas.upper,
      feas.bound.trans (Int.ofNat_le.mpr hr),feas.firstSize,feas.lastSize⟩
  have price := ok.windows α p q β big lower upper
  exact ⟨price.empty,fun l r a => price.visible l r (a.trans hl)⟩

private theorem floor_nat (hd : 0 < d) (hp : 1 ≤ p) (bound : p ≤ P/(d:ℤ)) :
    p ≤ (↑(P.toNat/d):ℤ) := by
  have h := (below_floor hd).mp bound
  have hmul : p.toNat * d ≤ P.toNat := by
    rw [mul_comm]
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul,show (↑p.toNat:ℤ) = p by omega]
    omega
  have := (Nat.le_div_iff_mul_le hd).mpr hmul
  omega

theorem pivot_center (h : StarSaturated.Canonical n m g c x y)
    (ha : StarSaturated.lengthOn g x y = A) (hd : 0 < d) (hp : 1 ≤ P) (hx : c+P ≤ x)
    (credits : ∀ p q : ℤ, 1 ≤ p → (m:ℤ) ≤ q →
      K p.toNat q.toNat + (creditsAt p q m B d).card ≤ StarLow.shorts m p q)
    (step : StepOK u ((n-1)/d) (leftLimit c d) (rightLimit n c d) m
      (if d ∣ g then P.toNat/d else 0) (reach P d).toNat
      ((reach P d).toNat + StarWidths.gap g A d) K cap) :
    StarLow.PivotStep n m g d u c x y P B (cap:ℤ) := by
  have ht : (↑(reach P d).toNat:ℤ) = reach P d := by
    have := reach_pos hp hd
    omega
  refine ⟨Int.natCast_nonneg _,?_,?_⟩
  · intro l r hl hr lower
    have room := StarWidths.room h.point d
    have pay := step.roots l r hl (by omega) hr (by omega)
    rwa [ht] at pay
  intro dg dx α p q β feas lower upper
  have pos := feas.pos.trans feas.lower
  have minq : (m:ℤ) ≤ q := by
    have := feas.pos
    have := feas.firstSize
    omega
  refine ⟨K p.toNat q.toNat,credits p q pos minq,?_⟩
  have dy : (d:ℤ) ∣ y-c := by
    have span : (d:ℤ) ∣ y-x := Int.natCast_dvd.mpr (dvd_trans dg h.leafGrid)
    simpa using dvd_add span dx
  have start : reach P d ≤ idx c d x := by
    apply (reach_le hd).mpr
    rw [idx,Int.mul_ediv_cancel' dx]
    omega
  have sep := (StarLow.separate h hd dg dx dy start upper).2
  rw [ha] at sep
  have f : Feasible m (rightLimit n c d) α p q β (↑(reach P d).toNat:ℤ) := by
    rwa [ht]
  have pay := step.windows α p q β f
    (by rw [ite_eq_left dg]; exact floor_nat hd pos lower) (by omega)
  rwa [ht] at pay

theorem pivot (h : StarSaturated.Canonical n m g c x y)
    (ha : StarSaturated.lengthOn g x y = A) (hd : 0 < d) (hp : 1 ≤ P) (hx : c+P ≤ x)
    (credits : ∀ p q : ℤ, 1 ≤ p → (m:ℤ) ≤ q →
      K p.toNat q.toNat + (creditsAt p q m B d).card ≤ StarLow.shorts m p q)
    (step : StepOK u ((n-1)/d) ((n-1)/d) ((n-1)/d) m
      (if d ∣ g then P.toNat/d else 0) (reach P d).toNat
      ((reach P d).toNat + StarWidths.gap g A d) K cap) :
    StarLow.PivotStep n m g d u c x y P B (cap:ℤ) := by
  have room := StarWidths.room h.point d
  exact pivot_center h ha hd hp hx credits (step.restrict (by omega) (by omega))

end
end Conjectures.Erdos272.Middle.StarGapExtra
