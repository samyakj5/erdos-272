module

public import LeanNext.StarSix

/-!
paper/tex/pairs.tex, Proposition pairs-pre and (eq:pairs-window), the
positive comparison. Replace the centre, pivot and marked endpoints by
two active widths, retaining only the span in step units. One table of
through prices and primitive reservations serves all stars of a board.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarWidths
open Finset ReserveGrid PairCells PairWindow PairPivot PairAggregate StarLeaves StarMixed
open scoped Classical BigOperators
noncomputable section

variable {n N m g d u l r a b A H : ℕ} {α p q β c x y P t cap : ℤ}
  {B C : Finset ℕ}

def gap (g A d : ℕ) : ℕ := (g/d)*(A-1)

/-- Side lengths a,b of the two active intervals. H denotes the
common span in units of d. -/
structure Sides (w m H a b : ℕ) : Prop where
  sep : 1 ≤ H
  total : a+b+1+H ≤ w
  left : m+a ≤ w
  right : m+b ≤ w

theorem room (hc : c ∈ board n) (d : ℕ) :
    leftLimit c d + rightLimit n c d ≤ (n-1)/d := by
  obtain ⟨h1,h2⟩ := mem_board.mp hc
  unfold leftLimit rightLimit
  rw [show n-1 = (c-1).toNat + ((n:ℤ)-c).toNat by omega]
  exact Nat.div_add_div_le_add_div

theorem separation (h : StarPositive.Record n m g c x y P B)
    (hd : d ∈ mixed n m g c x P) (hp : p ≤ P / (d:ℤ)) (hq : idx c d y ≤ q) :
    1 ≤ gap g (StarSaturated.lengthOn g x y) d ∧
      (gap g (StarSaturated.lengthOn g x y) d : ℤ) ≤ q-p := by
  have dv := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have dg : d ∣ g := dvd_trans dv (Nat.gcd_dvd_left _ _)
  have dx : (d:ℤ) ∣ x-c := Int.natCast_dvd.mpr (dvd_trans dv (Nat.gcd_dvd_right _ _))
  have gapD : (d:ℤ) ∣ y-x := Int.natCast_dvd.mpr (dvd_trans dg h.grid.leafGrid)
  have dy : (d:ℤ) ∣ y-c := by simpa using dvd_add gapD dx
  have pos : 0 < d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  let A := StarSaturated.lengthOn g x y
  have spans : gap g A d * d = (y-x).natAbs := by
    rw [gap, mul_comm (g/d),mul_assoc,Nat.div_mul_cancel dg,StarSaturated.width h.grid,
      mul_comm (A-1)]
  have order := h.grid.order
  have he : (d:ℤ) * gap g A d = y-x := by
    rw [mul_comm,← Nat.cast_mul,spans]
    omega
  constructor
  · change 1 ≤ gap g A d
    by_contra! low
    rw [show gap g A d = 0 by omega, Nat.cast_zero, mul_zero] at he
    omega
  have hx := h.bound
  have hstart := (below_floor pos).mp hp
  have hend := mul_le_mul_of_nonneg_left hq (Int.natCast_nonneg d)
  rw [idx, Int.mul_ediv_cancel' dy] at hend
  change (gap g A d : ℤ) ≤ q-p
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < d by omega)
  rw [mul_sub,he]
  omega

theorem sides (h : StarPositive.Record n m g c x y P B)
    (hd : d ∈ mixed n m g c x P)
    (w : Feasible m (rightLimit n c d) α p q β (reach P d))
    (hp : p ≤ P / (d:ℤ)) (hq : idx c d y ≤ q) :
    Sides ((n-1)/d) m (gap g (StarSaturated.lengthOn g x y) d) (p-α).toNat (β-q).toNat := by
  obtain ⟨sep,span⟩ := separation h hd hp hq
  have hr := room h.grid.point d
  obtain ⟨h1,h2,_,_,h5,h6,h7,h8⟩ := w
  exact ⟨sep,by omega,by omega,by omega⟩

/-- The value of suffix a b T concerns primitive pairs with at least
one endpoint in the last T points on the right. -/
structure Loss where
  root : ℕ → ℕ → ℕ
  whole : ℕ → ℕ → ℕ
  suffix : ℕ → ℕ → ℕ → ℕ

structure Safe (N : ℕ) (D : Loss) : Prop where
  root : ∀ l r : ℕ, l+r ≤ N → D.root l r ≤ (prim l r).card
  whole : ∀ α p q β : ℤ, 1 ≤ α → α ≤ p → p ≤ q → q ≤ β → β ≤ (N:ℤ) →
    D.whole (p-α).toNat (β-q).toNat ≤ primitiveCount (active α p q β)
  clipped : ∀ α p q β : ℤ, ∀ r : ℕ, 1 ≤ α → α ≤ p → p ≤ q → q ≤ β →
    β ≤ (N:ℤ) → p ≤ (r:ℤ) →
    D.suffix (p-α).toNat (β-q).toNat (β-max q (r:ℤ)).toNat +
      primitiveCount (active α p q β ∩ Icc 1 (r:ℤ)) ≤ primitiveCount (active α p q β)

variable {D : Loss}

def cellsAt (a l r : ℕ) : ℕ := (l+1)*(r-a) - (if a = 0 then 1 else 0)

/-- Relax the reach to a+1 while still deleting the cell (0,1). -/
theorem through_cells (ha : (a:ℤ)+1 ≤ t) (hr : t ≤ (r:ℤ)) :
    (throughCells t l r).card ≤ cellsAt a l r := by
  have sub : throughCells t l r ⊆ throughCells ((a:ℤ)+1) l r := by
    intro e he
    obtain ⟨hne,he⟩ := mem_erase.mp he
    obtain ⟨hl,hp,hu⟩ := mem_rect.mp he
    exact mem_erase.mpr ⟨hne,mem_rect.mpr ⟨hl,ha.trans hp,hu⟩⟩
  apply (card_le_card sub).trans
  rw [through_count (by omega) (ha.trans hr),cellsAt,
    show ((r:ℤ)-((a:ℤ)+1)+1).toNat = r-a by omega]
  split_ifs <;> omega

def volume (u a b : ℕ) : ℤ := (u:ℤ) * (((a+1)*(b+1) : ℕ):ℤ)

def base (D : Loss) (u a l r : ℕ) : ℤ :=
  (u:ℤ) * (cellsAt a l r : ℤ) - 100 * (D.root l r : ℤ)

/-- A single clipped-price table, indexed by a and b, independent of
the step, the centre, and every obstruction list. The option v=0
includes the small through extents. -/
structure Price (D : Loss) (N u a b : ℕ) (cap : ℤ) : Prop where
  empty : volume u a b - 100 * (D.whole a b : ℤ) ≤ cap
  visible : ∀ v : ℕ, v ≤ b → ∀ l r : ℕ, l+r ≤ N → a+1 ≤ r →
    (0 < v → a+v+2 ≤ r) →
    volume u a b + base D u a l r - 100 * (D.suffix a b (b-v) : ℤ) ≤ cap

def WindowGrid (D : Loss) (N u w m H : ℕ) (cap : ℤ) : Prop :=
  ∀ a b, Sides w m H a b → Price D N u a b cap

theorem visitor_volume (hp : α ≤ p) (hq : q ≤ β) (hu : 100 ≤ u) :
    awayTerm u m d C α p q β ≤ volume u (p-α).toNat (β-q).toNat -
      100 * (primitiveCount (active α p q β) : ℤ) := by
  have h : (ReserveGrid.rect α p q β).card = ((p-α).toNat+1)*((β-q).toNat+1) := by
    rw [ReserveGrid.rect, card_product, Int.card_Icc, Int.card_Icc]
    congr 1 <;> omega
  have hs : (creditsAt p q m C d).card ≤ (shortCells p q m).card :=
    card_le_card (filter_subset ..)
  have hh := mul_le_mul (show (100:ℤ) ≤ u by omega) (Int.ofNat_le.mpr hs)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  unfold volume awayTerm
  rw [h]
  omega

set_option maxHeartbeats 800000 in
theorem visible_price (safe : Safe N D) (price : Price D N u (p-α).toNat (β-q).toNat cap)
    (h1 : 1 ≤ α) (h2 : α ≤ p) (h3 : p < q) (h4 : q ≤ β) (h5 : β ≤ (N:ℤ))
    (hp : p ≤ t) (hr : t ≤ (r:ℤ)) (hb : (r:ℤ) ≤ β) (hl : l+r ≤ N) :
    throughTerm u t (active α p q β) l r ≤
      cap - (volume u (p-α).toNat (β-q).toNat - 100 * (primitiveCount (active α p q β) : ℤ)) := by
  have hh := price.visible ((r:ℤ)-q).toNat (by omega) l r hl (by omega) (by omega)
  have hroot := safe.root l r hl
  have hs := safe.clipped α p q β r h1 h2 h3.le h4 h5 (hp.trans hr)
  rw [show (β-max q (r:ℤ)).toNat = (β-q).toNat - ((r:ℤ)-q).toNat by omega] at hs
  have cells := through_cells (l := l) (a := (p-α).toNat) (by omega) hr
  have hu := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr cells) (Int.natCast_nonneg u)
  unfold base at hh
  unfold throughTerm
  omega

set_option maxHeartbeats 800000 in
theorem corrected_price (h : StarPositive.Record n m g c x y P B)
    (hd : d ∈ mixed n m g c x P)
    (w : Feasible m (rightLimit n c d) α p q β (reach P d))
    (hp : p ≤ P / (d:ℤ)) (hq : idx c d y ≤ q) (hu : 100 ≤ u)
    (safe : Safe (n-1) D)
    (grid : WindowGrid D (n-1) u ((n-1)/d) m (gap g (StarSaturated.lengthOn g x y) d) cap) :
    corrected u m d (leftLimit c d) C α p q β (reach P d) ≤ cap := by
  have price := grid _ _ (sides h hd w hp hq)
  have hr := room h.grid.point d
  have hsize := Nat.div_le_self (n-1) d
  obtain ⟨sep,span⟩ := separation h hd hp hq
  have hstrict : p < q := by omega
  have hN : β ≤ ((n-1:ℕ):ℤ) := by have := w.bound; omega
  let X := active α p q β
  let U := volume u (p-α).toNat (β-q).toNat - 100 * (primitiveCount X : ℤ)
  have hU : U ≤ cap := by
    have hwhole := safe.whole α p q β w.pos w.lower hstrict.le w.upper hN
    have hempty := price.empty
    unfold U X
    omega
  have hmax : throughMax u (leftLimit c d) (reach P d) β X ≤ (cap-U).toNat := by
    refine Finset.sup_le fun z hz => ?_
    obtain ⟨hl,hr'⟩ := mem_product.mp hz
    have hl' := (mem_Icc.mp hl).2
    obtain ⟨ht,hb⟩ := mem_Icc.mp hr'
    have hβ := w.bound
    have h₀ := hstrict.trans_le w.upper
    have h₁ := w.pos.trans w.lower
    have right : (z.2:ℤ) ≤ β := by omega
    have room' : z.1+z.2 ≤ n-1 := by omega
    exact Int.toNat_le_toNat (visible_price (l:=z.1) (r:=z.2) safe price w.pos w.lower hstrict w.upper hN
      w.reach (by omega) right room')
  have hv : awayTerm u m d C α p q β ≤ U := visitor_volume w.lower w.upper hu
  change awayTerm u m d C α p q β + (throughMax u (leftLimit c d) (reach P d) β X:ℤ) ≤ cap
  omega

/-- These are the columns left after eliminating x,y,c,P and both
blocker lists. A is the common cardinality. -/
def credit (m g A : ℕ) : ℕ := max 1 (m+1-A-PairRay.exceptionCost g)

structure Domain (n m g A : ℕ) : Prop where
  high : 3 ≤ m
  short : m ≤ 1+n/2
  ratio : 4*m < 3*n
  direct : StarNumerics.threshold n < m
  step : 2 ≤ g
  size : 2 ≤ A
  minimum : A ≤ m
  sparse : 2*A ≤ n+1
  span : g*(A-1) ≤ n-2
  cut : (n-1)/4 + (n-1-m).choose 2 + credit m g A < TripleEnd.apCost n

theorem domain (h : StarPositive.Record n m g c x y P B) :
    Domain n m g (StarSaturated.lengthOn g x y) := by
  have cut := h.grid.direct
  have hs := StarSaturated.margin_eq h.grid
  unfold StarSaturated.margin StarSaturated.credit at hs
  refine ⟨h.grid.high,h.grid.restricted,h.grid.short,h.grid.threshold,h.grid.positive,
    h.grid.pairs,h.grid.minimum,h.grid.sparse,?_,?_⟩
  · rw [← StarSaturated.width h.grid]
    have := h.grid.last
    have := h.grid.order
    have := h.pos
    have := h.bound
    have := (mem_board.mp h.grid.point).1
    omega
  unfold credit
  rwa [← hs]

def early (n m g : ℕ) : Finset ℕ :=
  (Icc 1 6).filter fun d => d ∣ g ∧ m ≤ (n-1)/d

theorem early_sub (h : StarPositive.Record n m g c x y P B) :
    StarSix.indices n m g c x P ⊆ early n m g := by
  intro d hd
  obtain ⟨he,h6⟩ := mem_filter.mp hd
  obtain ⟨hd,_,hs⟩ := mem_filter.mp he
  have hpos := Nat.pos_of_mem_divisors hd
  have hm := h.grid.high
  have hu := (Nat.le_div_iff_mul_le (show 0 < m by omega)).mp hs
  have hc := (mem_board.mp h.grid.point).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,h6⟩,
    dvd_trans (Nat.mem_divisors.mp hd).1 (Nat.gcd_dvd_left _ _),?_⟩
  apply (Nat.le_div_iff_mul_le hpos).mpr
  rw [mul_comm]
  omega

/-- Numerical test at one (m,g,A). The same price grid works for all
divisors and classes. The target includes the tail from StarEarly. -/
def Row (D : Loss) (n m g A : ℕ) : Prop :=
  ∃ f : ℕ → ℕ,
    (∀ d ∈ early n m g, 105 * StarEarly.fee n m d ≤ f d ∨
      WindowGrid D (n-1) 105 ((n-1)/d) m (gap g A d) (5 * (pureRate n d : ℤ) + f d)) ∧
    55*n + 105 * StarEarly.tail n m g + (∑ d ∈ early n m g, f d) <
      105 * ((n-1)/4 + 1 + credit m g A) + 5 * (n-1-m).choose 2

def Table (D : Loss) (n : ℕ) : Prop := ∀ m g A, Domain n m g A → Row D n m g A

theorem six_check (h : StarPositive.Record n m g c x y P B) (safe : Safe (n-1) D)
    (row : Row D n m g (StarSaturated.lengthOn g x y)) : StarSix.Check n m g c x y P := by
  obtain ⟨f,hf,budget⟩ := row
  intro C _
  refine ⟨f,?_,?_⟩
  · intro d hd
    rcases hf d (early_sub h hd) with fee|grid
    · exact .inl fee
    right
    intro α p q β w hp hy
    exact .inr (corrected_price h (mem_filter.mp hd).1 w hp hy (by decide : 100 ≤ 105) safe grid)
  have hsum : (∑ d ∈ StarSix.indices n m g c x P, f d) ≤ ∑ d ∈ early n m g, f d :=
    sum_le_sum_of_subset (early_sub h)
  exact lt_of_le_of_lt (Nat.add_le_add_left hsum _) budget

theorem six_table (safe : Safe (n-1) D) (table : Table D n) : StarSix.Table n := by
  intro m g c x y P B h
  exact .inr (six_check h safe (table _ _ _ (domain h)))

theorem pairCase (lower : 100 ≤ n) (upper : n ≤ 299)
    (safe : Safe (n-1) D) (table : Table D n) : MiddleBridge.PairCase n :=
  StarSix.pairCase lower upper (six_table safe table)

end
end Conjectures.Erdos272.Middle.StarWidths
