module

public import LeanNext.StarWidths

/-!
paper/tex/pairs.tex, Proposition pairs-pre, the finite calculation
at lines 599–675. For fixed common step g, compare whole intervals of
board sizes, least avoider sizes and common progression lengths using
the worst endpoints of each term separately.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarRanges
open Finset WorstPoint StarWidths
open scoped Classical BigOperators
noncomputable section

variable {n N lo hi m m₀ m₁ g A A₀ A₁ d k w W u H h a b : ℕ}
  {D : Loss} {cap : ℤ}

/-- At the two boundary values the quadratic formula dominates the
short-tail formula. This is the only case where monotonicity needs
a comparison between the two different polynomials. -/
theorem transition (hl : w+3 ≤ 2*k) (hu : 2*k ≤ w+4) :
    2*(w+2-k)*(w+3-k) ≤ (w+2)^2-2*k*(k-1) := by
  set j := w+2-k
  have hh : k = j+1 ∨ k = j+2 := by omega
  have hr : w+3-k = j+1 := by omega
  have hw : w+2 = k+j := by omega
  rw [hr]
  apply Nat.le_sub_of_add_le
  rw [hw]
  rcases hh with hk|hk
  · rw [hk,show j+1-1 = j by omega]
    nlinarith
  rw [hk,show j+2-1 = j+1 by omega]
  exact le_of_eq (by ring)

theorem height_step (k w : ℕ) : capacity (k+1) w ≤ capacity k w := by
  unfold capacity
  by_cases hz : w+1 < k+1
  · rw [ite_eq_left hz]
    exact Nat.zero_le _
  rw [ite_eq_right hz,ite_eq_right (show ¬ w+1 < k by omega)]
  by_cases hnew : 2*(k+1) ≤ w+4
  · rw [ite_eq_left hnew,ite_eq_left (show 2*k ≤ w+4 by omega)]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul (by omega) (by omega)) _
  rw [ite_eq_right hnew]
  have ht : 2*(w+2-(k+1))*(w+3-(k+1)) ≤ 2*(w+2-k)*(w+3-k) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
  split
  next h => exact ht.trans (transition (by omega) h)
  exact ht

theorem width_step (k w : ℕ) : capacity k w ≤ capacity k (w+1) := by
  unfold capacity
  by_cases hz : w+1 < k
  · rw [ite_eq_left hz]
    exact Nat.zero_le _
  rw [ite_eq_right hz,ite_eq_right (show ¬ w+1+1 < k by omega)]
  by_cases hold : 2*k ≤ w+4
  · rw [ite_eq_left hold,ite_eq_left (show 2*k ≤ w+1+4 by omega)]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_left (by omega) 2) _
  rw [ite_eq_right hold]
  have ht : 2*(w+2-k)*(w+3-k) ≤ 2*(w+1+2-k)*(w+1+3-k) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
  split
  next h => exact ht.trans (transition (by omega) h)
  exact ht

theorem capacity_le (hm : m₀ ≤ m) (hw : w ≤ W) : capacity m w ≤ capacity m₀ W := by
  apply le_trans (b := capacity m₀ w)
  · induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact (height_step i w).trans ih
  induction W, hw using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (width_step m₀ j)

theorem fee_le (hn : n ≤ hi) (hm : m₀ ≤ m) (d : ℕ) :
    StarEarly.fee n m d ≤ StarEarly.fee hi m₀ d :=
  Nat.div_le_div_right (capacity_le hm (Nat.div_le_div_right (Nat.sub_le_sub_right hn 1)))

theorem tail_le (hn : n ≤ hi) (hm : m₀ ≤ m) (g : ℕ) :
    StarEarly.tail n m g ≤ StarEarly.tail hi m₀ g :=
  sum_le_sum fun i _ => fee_le hn hm i

theorem pure_rate (hn : 100 ≤ n) (hd : d ≤ 6) : ReserveGrid.pureRate n d = 66 := by
  unfold ReserveGrid.pureRate ReserveGrid.room
  rw [ite_eq_left (show 2*d < n by omega),ite_eq_left (show 3*d < n by omega),
    ite_eq_left (show 4*d < n by omega),ite_eq_left (show 8*d < n by omega),
    ite_eq_left (show 12*d < n by omega)]

theorem safe_down (safe : StarWidths.Safe N D) (hn : n ≤ N) : StarWidths.Safe n D := by
  refine ⟨fun l r h => safe.root l r (h.trans hn),?_,?_⟩
  · intro α p q β h1 h2 h3 h4 h5
    exact safe.whole α p q β h1 h2 h3 h4 (h5.trans (Int.ofNat_le.mpr hn))
  intro α p q β r h1 h2 h3 h4 h5 h6
  exact safe.clipped α p q β r h1 h2 h3 h4 (h5.trans (Int.ofNat_le.mpr hn)) h6

theorem price_down (price : Price D N u a b cap) (hn : n ≤ N) : Price D n u a b cap :=
  ⟨price.empty,fun v hv l r hsum hl hr => price.visible v hv l r (hsum.trans hn) hl hr⟩

theorem grid_down (grid : WindowGrid D N u W m₀ h cap)
    (hn : n ≤ N) (hw : w ≤ W) (hm : m₀ ≤ m) (hpos : 1 ≤ h) (hh : h ≤ H) :
    WindowGrid D n u w m H cap := by
  intro a b sides
  obtain ⟨_,ht,hl,hr⟩ := sides
  exact price_down (grid a b ⟨hpos,by omega,by omega,by omega⟩) hn

/-- The common price table has width N. For all boards 100 to 299
one may take N=298. There is no requirement that a box consist only
of admissible rows. Its conclusion applies even at interior rows. -/
def Box (D : Loss) (N lo hi m₀ m₁ g A₀ A₁ : ℕ) : Prop :=
  2 ≤ A₀ ∧ ∃ f : ℕ → ℕ,
    (∀ d ∈ early hi m₀ g, 105 * StarEarly.fee hi m₀ d ≤ f d ∨
      WindowGrid D N 105 ((hi-1)/d) m₀ (StarWidths.gap g A₀ d) (330 + (f d : ℤ))) ∧
    55*hi + 105 * StarEarly.tail hi m₀ g + (∑ d ∈ early hi m₀ g, f d) <
      105 * ((lo-1)/4 + 1 + credit m₀ g A₁) + 5 * (lo-1-m₁).choose 2

theorem row_of_box (box : Box D N lo hi m₀ m₁ g A₀ A₁)
    (hn : 100 ≤ n) (hN : n-1 ≤ N) (hg : 2 ≤ g)
    (hl : lo ≤ n) (hu : n ≤ hi) (hm : m₀ ≤ m) (hm' : m ≤ m₁)
    (ha : A₀ ≤ A) (ha' : A ≤ A₁) : Row D n m g A := by
  obtain ⟨ha0,f,hf,hcost⟩ := box
  have hsub : early n m g ⊆ early hi m₀ g := by
    intro i he
    obtain ⟨hi',hd,hs⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hi',hd,hm.trans (hs.trans
      (Nat.div_le_div_right (Nat.sub_le_sub_right hu 1)))⟩
  refine ⟨f,?_,?_⟩
  · intro d hd
    rcases hf d (hsub hd) with fee|grid
    · exact .inl ((Nat.mul_le_mul_left 105 (fee_le hu hm d)).trans fee)
    right
    have hdiv := (mem_filter.mp hd).2.1
    obtain ⟨h1,h6⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hgd : 1 ≤ g/d := (Nat.le_div_iff_mul_le h1).mpr (by
      rw [one_mul]
      exact Nat.le_of_dvd (by omega) hdiv)
    have hgap : 1 ≤ StarWidths.gap g A₀ d :=
      Nat.mul_pos hgd (show 0 < A₀-1 by omega)
    have hgap' : StarWidths.gap g A₀ d ≤ StarWidths.gap g A d :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ha 1)
    rw [pure_rate hn h6]
    exact grid_down grid hN (Nat.div_le_div_right (Nat.sub_le_sub_right hu 1)) hm hgap hgap'
  have fee := tail_le hu hm g
  have sum : (∑ d ∈ early n m g, f d) ≤ ∑ d ∈ early hi m₀ g, f d :=
    sum_le_sum_of_subset hsub
  have saving : credit m₀ g A₁ ≤ credit m g A := by unfold credit; omega
  have ch := Nat.choose_le_choose 2 (show lo-1-m₁ ≤ n-1-m by omega)
  omega

/-- A numerical covering condition. Different g may use different
partitions, and overlaps and omitted inadmissible rows are harmless. -/
def Cover (D : Loss) (N n : ℕ) : Prop :=
  ∀ m g A, Domain n m g A →
    ∃ lo hi m₀ m₁ A₀ A₁, lo ≤ n ∧ n ≤ hi ∧ m₀ ≤ m ∧ m ≤ m₁ ∧ A₀ ≤ A ∧ A ≤ A₁ ∧
      Box D N lo hi m₀ m₁ g A₀ A₁

theorem table (hn : 100 ≤ n) (hN : n-1 ≤ N) (cover : Cover D N n) : Table D n := by
  intro m g A h
  obtain ⟨lo,hi,m₀,m₁,A₀,A₁,hl,hu,hm,hm',ha,ha',box⟩ := cover m g A h
  exact row_of_box box hn hN h.step hl hu hm hm' ha ha'

theorem pairCase (hn : 100 ≤ n) (hu : n ≤ 299) (safe : StarWidths.Safe 298 D)
    (cover : Cover D 298 n) : MiddleBridge.PairCase n :=
  StarWidths.pairCase hn hu (safe_down safe (by omega)) (table hn (by omega) cover)

end
end Conjectures.Erdos272.Middle.StarRanges
