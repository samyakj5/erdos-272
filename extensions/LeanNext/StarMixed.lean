module

public import LeanNext.StarPositive

/-!
paper/tex/pairs.tex, (eq:pairs-window), lines 457–526, and Proposition
pairs-pre, positive test at 657–675. The actual mixed indices lie in
a short divisor list. A single upper bound can cover any block of
feasible windows, including the whole range or an individual window.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarMixed
open Finset ReserveGrid PairCells PairWindow PairPivot PairAggregate StarLeaves
open scoped Classical BigOperators
noncomputable section

variable {n m g d u L R : ℕ} {c x y P α p q β a i j b t : ℤ}
  {B : Finset ℕ} {X Y Z : Block}

def mixed (n m g : ℕ) (c x P : ℤ) : Finset ℕ :=
  (Nat.gcd g (x-c).natAbs).divisors.filter fun d =>
    d ≤ P.toNat ∧ d ≤ ((n:ℤ)-c).toNat / m

/-- All other live indices are through-only. The last bound is
stronger than the unrestricted board bound (n-1)/(m-1). -/
theorem index (hg : 0 < g) (hm : 0 < m) (hd : 0 < d)
    (dg : d ∣ g) (dx : (d:ℤ) ∣ x-c)
    (w : Feasible m (rightLimit n c d) α p q β (reach P d))
    (hp : p ≤ P / (d:ℤ)) : d ∈ mixed n m g c x P := by
  have hpos : 1 ≤ p := w.pos.trans w.lower
  have hP := (below_floor hd).mp (hpos.trans hp)
  rw [mul_one] at hP
  have hsize : m ≤ rightLimit n c d := by
    have := w.lastSize
    have := w.bound
    omega
  have hmul := (Nat.le_div_iff_mul_le hd).mp hsize
  rw [mul_comm] at hmul
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,?_⟩,by omega,
    (Nat.le_div_iff_mul_le hm).mpr hmul⟩
  · exact Nat.dvd_gcd dg (Int.natCast_dvd.mp dx)
  exact (Nat.gcd_pos_of_pos_left _ hg).ne'

/-- The part of a primitive-pair reservation not returned by clipping
to Z increases with the set of active positions. -/
theorem clipped (h : X ⊆ Y) (Z : Block) :
    primitiveCount (Y ∩ Z) + primitiveCount X ≤
      primitiveCount Y + primitiveCount (X ∩ Z) := by
  have hu : sift (pairs (Y ∩ Z)) ∪ sift (pairs X) ⊆ sift (pairs Y) := by
    intro e he
    rcases mem_union.mp he with h'|h'
    · obtain ⟨he,hg⟩ := mem_sift.mp h'
      obtain ⟨hl,hr,ho⟩ := mem_pairs.mp he
      exact mem_sift.mpr ⟨mem_pairs.mpr ⟨(mem_inter.mp hl).1,(mem_inter.mp hr).1,ho⟩,hg⟩
    obtain ⟨he,hg⟩ := mem_sift.mp h'
    obtain ⟨hl,hr,ho⟩ := mem_pairs.mp he
    exact mem_sift.mpr ⟨mem_pairs.mpr ⟨h hl,h hr,ho⟩,hg⟩
  have hi : sift (pairs (Y ∩ Z)) ∩ sift (pairs X) ⊆ sift (pairs (X ∩ Z)) := by
    intro e he
    obtain ⟨h1,h2⟩ := mem_inter.mp he
    obtain ⟨hl,hr,_⟩ := mem_pairs.mp (mem_sift.mp h1).1
    obtain ⟨hl',hr',ho⟩ := mem_pairs.mp (mem_sift.mp h2).1
    exact mem_sift.mpr ⟨mem_pairs.mpr ⟨mem_inter.mpr ⟨hl',(mem_inter.mp hl).2⟩,
      mem_inter.mpr ⟨hr',(mem_inter.mp hr).2⟩,ho⟩,(mem_sift.mp h2).2⟩
  unfold primitiveCount
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card hu) (card_le_card hi)

def net (u L : ℕ) (t β : ℤ) (X : Block) : ℤ :=
  (throughMax u L t β X : ℤ) - 100 * (primitiveCount X : ℤ)

set_option maxHeartbeats 800000 in
theorem net_le (h : X ⊆ Y) (hb : β ≤ b) (u L : ℕ) (t : ℤ) :
    net u L t β Y ≤ net u L t b X := by
  have hh : primitiveCount X ≤ primitiveCount Y := by
    apply card_le_card
    intro e he
    obtain ⟨he,hg⟩ := mem_sift.mp he
    obtain ⟨hl,hr,ho⟩ := mem_pairs.mp he
    exact mem_sift.mpr ⟨mem_pairs.mpr ⟨h hl,h hr,ho⟩,hg⟩
  suffices ht : throughMax u L t β Y ≤
      throughMax u L t b X + 100 * primitiveCount Y - 100 * primitiveCount X by
    unfold net
    omega
  refine Finset.sup_le fun z hz => ?_
  obtain ⟨hl,hr⟩ := mem_product.mp hz
  obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr
  have hz' : z ∈ Icc 0 L ×ˢ Icc t.toNat b.toNat :=
    mem_product.mpr ⟨hl,mem_Icc.mpr ⟨hr1,by omega⟩⟩
  have hu : (throughTerm u t X z.1 z.2).toNat ≤ throughMax u L t b X :=
    Finset.le_sup (s := Icc 0 L ×ˢ Icc t.toNat b.toNat)
      (f := fun w => (throughTerm u t X w.1 w.2).toNat) hz'
  have hc := clipped h (Icc 1 (z.2:ℤ))
  change (throughTerm u t Y z.1 z.2).toNat ≤ _
  unfold throughTerm at hu ⊢
  omega

/-- The uncredited part counts just the cells of length at least m. -/
def longCells (m : ℕ) (α p q β : ℤ) : Pool :=
  ReserveGrid.rect α p q β \ shortCells p q m

theorem long_mono (ha : a ≤ α) (hi : p ≤ i) (hj : j ≤ q) (hb : β ≤ b) :
    longCells m α p q β ⊆ longCells m a i j b := by
  intro e he
  obtain ⟨hr,hs⟩ := mem_sdiff.mp he
  obtain ⟨⟨hl,hp⟩,⟨hq,hu⟩⟩ := mem_rect.mp hr
  refine mem_sdiff.mpr ⟨mem_rect.mpr ⟨⟨ha.trans hl,hp.trans hi⟩,
    ⟨hj.trans hq,hu.trans hb⟩⟩,?_⟩
  intro h'
  have he' := (mem_short.mp h').2.2.2
  exact hs (mem_short.mpr ⟨by omega,hp,hq,he'⟩)

theorem credit_mono (hi : p ≤ i) (hj : j ≤ q) :
    creditsAt p q m B d ⊆ creditsAt i j m B d := by
  intro e he
  obtain ⟨hs,hc⟩ := mem_filter.mp he
  obtain ⟨hl,hp,hq,hu⟩ := mem_short.mp hs
  exact mem_filter.mpr ⟨mem_short.mpr ⟨by omega,hp.trans hi,hj.trans hq,hu⟩,hc⟩

/-- Outer bounds on the rectangle, inner bound on the active set.
The latter can be empty in a coarse comparison. -/
def envelope (u m d L : ℕ) (B : Finset ℕ) (a i j b t : ℤ) (Z : Block) : ℤ :=
  (u:ℤ) * ((longCells m a i j b).card:ℤ) +
    100 * ((creditsAt i j m B d).card:ℤ) + net u L t b Z

set_option maxHeartbeats 800000 in
theorem exact_envelope (w : Feasible m R α p q β t) :
    corrected u m d L B α p q β t = envelope u m d L B α p q β t (active α p q β) := by
  have sub : shortCells p q m ⊆ ReserveGrid.rect α p q β := by
    intro e he
    obtain ⟨hl,hp,hq,hu⟩ := mem_short.mp he
    have := w.firstSize
    have := w.lastSize
    exact mem_rect.mpr ⟨⟨by omega,hp⟩,⟨hq,by omega⟩⟩
  have eq : ((longCells m α p q β).card:ℤ) + ((shortCells p q m).card:ℤ) =
      ((ReserveGrid.rect α p q β).card:ℤ) := by
    rw [← Nat.cast_add]
    exact congrArg (fun k : ℕ => (k:ℤ)) (card_sdiff_add_card_eq_card sub)
  unfold corrected awayTerm envelope net
  rw [← eq]
  ring

theorem envelope_bound (w : Feasible m R α p q β t)
    (ha : a ≤ α) (hi : p ≤ i) (hj : j ≤ q) (hb : β ≤ b)
    (hz : Z ⊆ active α p q β) :
    corrected u m d L B α p q β t ≤ envelope u m d L B a i j b t Z := by
  rw [exact_envelope w]
  unfold envelope
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (card_le_card (long_mono ha hi hj hb)))
      (Int.natCast_nonneg u))
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (card_le_card (credit_mono hi hj)))
      (by decide : (0:ℤ) ≤ 100))) (net_le hz hb u L t)

/-- An inner active set for an entire range of windows. -/
theorem inner (ha : α ≤ a) (hi : i ≤ p) (hj : q ≤ j) (hb : b ≤ β) :
    active a i j b ⊆ active α p q β := by
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨hl,hr⟩ := mem_Ico.mp hz
    exact mem_union.mpr (.inl (mem_Ico.mpr ⟨ha.trans hl,hr.trans_le hi⟩))
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hz
  exact mem_union.mpr (.inr (mem_Ioc.mpr ⟨hj.trans_lt hl,hr.trans hb⟩))

def corner (n m d u : ℕ) (c y P : ℤ) (B : Finset ℕ) : ℤ :=
  let r := (rightLimit n c d:ℤ)
  envelope u m d (leftLimit c d) B 1 (min (P / (d:ℤ)) (r-m+1))
    (max (idx c d y) (m:ℤ)) r (reach P d) ∅

/-- This calculation uses no α,p,q,β loop. -/
theorem one_corner (w : Feasible m (rightLimit n c d) α p q β (reach P d))
    (hp : p ≤ P / (d:ℤ)) (hy : idx c d y ≤ q) :
    corrected u m d (leftLimit c d) B α p q β (reach P d) ≤ corner n m d u c y P B := by
  have := w.pos
  have := w.lastSize
  have := w.firstSize
  have := w.bound
  exact envelope_bound w w.pos (le_min hp (by omega)) (max_le hy (by omega))
    w.bound (empty_subset _)

/-- The surviving list has no index above 19. From board 84 on
there is none above 15, even before sieving by the gcd. -/
theorem limited (h : StarPositive.Record n m g c x y P B)
    (hd : d ∈ mixed n m g c x P) : d ≤ 19 ∧ (84 ≤ n → d ≤ 15) := by
  have h3 := h.grid.high
  have ht := h.grid.threshold
  have hs : n ≤ 12*m+23 := by
    unfold StarNumerics.threshold at ht
    split at ht <;> omega
  have hc := (mem_board.mp h.grid.point).1
  have hmul := (Nat.le_div_iff_mul_le (show 0 < m by omega)).mp (mem_filter.mp hd).2.2
  constructor
  · by_contra! h'
    have := Nat.mul_le_mul_right m (show 20 ≤ d by omega)
    omega
  intro hn
  by_contra! h'
  have := Nat.mul_le_mul_right m (show 16 ≤ d by omega)
  omega

/-- The exact mixed test. Divisibility at the other endpoint and the
additional start bound are consequences of the record. -/
theorem marked_iff (h : StarPositive.Record n m g c x y P B) (hd : 0 < d) :
    MarkedStep n m g d u c x y P B t ↔
      (throughMax u (leftLimit c d) (reach P d) (rightLimit n c d) ∅ : ℤ) ≤ t ∧
      (d ∈ mixed n m g c x P → ∀ α p q β,
        Feasible m (rightLimit n c d) α p q β (reach P d) →
        p ≤ P / (d:ℤ) → idx c d y ≤ q →
        corrected u m d (leftLimit c d) B α p q β (reach P d) ≤ t) := by
  unfold MarkedStep
  apply and_congr_right
  intro _
  constructor
  · intro old he α p q β w hp hy
    have dv := (Nat.mem_divisors.mp (mem_filter.mp he).1).1
    have dg : d ∣ g := dvd_trans dv (Nat.gcd_dvd_left _ _)
    have dx : (d:ℤ) ∣ x-c := Int.natCast_dvd.mpr (dvd_trans dv (Nat.gcd_dvd_right _ _))
    have gap : (d:ℤ) ∣ y-x := Int.natCast_dvd.mpr (dvd_trans dg h.grid.leafGrid)
    have dy : (d:ℤ) ∣ y-c := by simpa using dvd_add gap dx
    have hx : p ≤ idx c d x := by
      have := h.bound
      have := (below_floor hd).mp hp
      exact (below_floor hd).mpr (by omega)
    exact old dg dx dy α p q β w hp hx hy
  intro fresh dg dx _ α p q β w hp _ hy
  have hg := h.grid.positive
  have hm := h.grid.high
  exact fresh (index (by omega) (by omega) hd dg dx w hp) α p q β w hp hy

def fast (n m g d u : ℕ) (c x y P : ℤ) (B : Finset ℕ) : ℤ :=
  max (throughMax u (leftLimit c d) (reach P d) (rightLimit n c d) ∅ : ℤ)
    (if d ∈ mixed n m g c x P then corner n m d u c y P B else 0)

theorem fast_valid (h : StarPositive.Record n m g c x y P B) (hd : 0 < d) :
    MarkedStep n m g d u c x y P B (fast n m g d u c x y P B) := by
  apply (marked_iff h hd).mpr
  refine ⟨le_max_left _ _,?_⟩
  intro he α p q β w hp hy
  unfold fast
  rw [ite_eq_left he]
  exact (one_corner w hp hy).trans (le_max_right _ _)

/-- A sufficient price check with no window quantifiers. If this
bound loses too much, marked_iff and envelope_bound allow localized
refinement while retaining the exact theorem for the same record. -/
def Quick (n m g : ℕ) (c x y P : ℤ) (B : Finset ℕ) : Prop :=
  ∃ u : ℕ, 100 ≤ u ∧
    markedOverhead n m g u c x y (c+P) B +
      (∑ d ∈ live n B, fast n m g d u c x y P B) <
        target n m u (StarSaturated.credit m g x y)

theorem paid (h : StarPositive.Record n m g c x y P B) (test : Quick n m g c x y P B) :
    StarPositive.Paid n m g c x y P B := by
  obtain ⟨u,hu,fee⟩ := test
  exact ⟨u,hu,fun d => fast n m g d u c x y P B,
    fun _ hd => fast_valid h (mem_Icc.mp (mem_filter.mp hd).1).1,fee⟩

end
end Conjectures.Erdos272.Middle.StarMixed
