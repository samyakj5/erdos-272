module

public import LeanNext.PairDiscard

/-!
paper/tex/pairs.tex, Proposition pairs-pre, equations pairs-window and
pairs-budget. Use the whole common progression of the avoiders. Its
first two terms force every visiting step and every obstruction product
to divide its step. Its extremes restrict both the live and blocked grids.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarLeaves
open Finset ReserveGrid PairAggregate PairBlockers PairWindow PairPivot
open scoped Classical BigOperators
noncomputable section

variable {n m g d u σ : ℕ} {c x y p P a α i j β : ℤ} {F : Family}
  {B : Finset ℕ} {S W : Block}

/-- Only these three common positions are needed by the price bounds. -/
structure Marks (F : Family) (n g : ℕ) (c x y : ℤ) : Prop where
  first : x ∈ available F c n
  next : x + (g:ℤ) ∈ available F c n
  last : y ∈ available F c n

theorem Marks.step (h : Marks F n g c x y) (hs : S ∈ avoids F c) (hl : Line S d) :
    d ∣ g := by
  apply Int.natCast_dvd_natCast.mp
  simpa using hl.divides ((mem_available.mp h.first).2 S hs) ((mem_available.mp h.next).2 S hs)

/-- A blocked row of step d is determined by its two endpoints. The
parameter p is an absolute upper limit on the first endpoint. -/
def boxes (n m g d : ℕ) (x y p : ℤ) : Pool :=
  (board n ×ˢ board n).filter fun e =>
    d ∣ g ∧ e.1 ≤ x ∧ e.1 ≤ p ∧ y ≤ e.2 ∧ (d:ℤ) ∣ x-e.1 ∧
      (d:ℤ) ∣ e.2-x ∧ ((m:ℤ)-1)*d ≤ e.2-e.1

def markedCost (n m g : ℕ) (x y p : ℤ) (B : Finset ℕ) : ℕ :=
  ∑ d ∈ (Icc 1 n).filter (Blocked B), (boxes n m g d x y p).card

def Starts (F : Family) (c p : ℤ) : Prop :=
  ∀ S ∈ avoids (regular F) c, lo S ≤ p

/-- The endpoint pair stays feasible when the progression is filled
on a finer grid. This also tests every proposed obstruction witness. -/
theorem in_boxes (h : Marks F n g c x y) (hb : Inside n F)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hp : Starts F c p)
    (hs : S ∈ avoids (regular F) c) (hd : d ∣ step S) :
    (lo S,hi S) ∈ boxes n m g d x y p := by
  obtain ⟨ht,hc⟩ := mem_avoids.mp hs
  obtain ⟨hsf,ha,_⟩ := mem_regular.mp ht
  have hv := mem_avoids.mpr ⟨hsf,hc⟩
  have hx := (mem_available.mp h.first).2 S hv
  have hy := (mem_available.mp h.last).2 S hv
  have hl := ha.line
  have dv := Int.natCast_dvd_natCast.mpr hd
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hb hsf (lo_mem ha.ne),hb hsf (hi_mem ha.ne)⟩,
    dvd_trans hd (h.step hv hl),lo_le hx,hp S hs,le_hi hy,
    dvd_trans dv (hl.divides (lo_mem ha.ne) hx),dvd_trans dv (hl.divides hx (hi_mem ha.ne)),?_⟩
  change ((m:ℤ)-1)*d ≤ hi S - lo S
  rw [hl.width]
  have size := hm S hv
  have upper := Nat.le_of_dvd hl.pos hd
  have pos := card_pos.mpr ha.ne
  exact (mul_le_mul_of_nonneg_right (show (m:ℤ)-1 ≤ (S.card:ℤ)-1 by omega)
    (Int.natCast_nonneg d)).trans (mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr upper) (by omega))

theorem marked_bound (h : Marks F n g c x y) (hf : Good F) (hb : Inside n F)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hp : Starts F c p) (ho : Witnessed F c B) :
    blockedRows F n B ≤ markedCost n m g x y p B := by
  unfold blockedRows markedCost
  apply sum_le_sum
  intro d hd
  apply count_inj (fun S => (lo S,hi S))
  · intro S hs
    obtain ⟨hr,he⟩ := mem_byStep.mp hs
    have hcs := (blocked_row hf ho (mem_filter.mp hd).2 hs).2
    exact in_boxes h hb hm hp (mem_avoids.mpr ⟨hr,hcs⟩) (by rw [he])
  · intro S hs T ht he
    exact (byStep_line (F:=F) Subset.rfl hs).ext (byStep_line (F:=F) Subset.rfl ht)
      (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- Restrictions on the list of first obstructing prime powers. -/
structure ListOK (n m g : ℕ) (c x y p : ℤ) (B : Finset ℕ) : Prop where
  range : Candidate (limit n m) B
  product : (∏ i ∈ B, i) ∣ g
  residue : ∀ i ∈ B, ¬ (i:ℤ) ∣ x-c
  filled : ∀ i ∈ B, (boxes n m g i x y p).Nonempty

theorem list_ok (h : Marks F n g c x y) (hb : Inside n F)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hp : Starts F c p)
    (ho : Witnessed F c B) (ht : Candidate (limit n m) B) :
    ListOK n m g c x y p B := by
  have claim (d) (hd : d ∈ B) : ¬ (d:ℤ) ∣ x-c ∧ (boxes n m g d x y p).Nonempty := by
    obtain ⟨S,hs,dv,hmiss⟩ := ho d hd
    obtain ⟨hsf,ha,_⟩ := mem_regular.mp hs
    have hv := Int.natCast_dvd_natCast.mpr dv
    have hcs : c ∉ S := fun hc => hmiss (dvd_trans hv (ha.line.divides hc (lo_mem ha.ne)))
    have hx := (mem_available.mp h.first).2 S (mem_avoids.mpr ⟨hsf,hcs⟩)
    refine ⟨?_,(lo S,hi S),in_boxes h hb hm hp (mem_avoids.mpr ⟨hs,hcs⟩) dv⟩
    intro hxc
    apply hmiss
    simpa using dvd_add (dvd_trans hv (ha.line.divides hx (lo_mem ha.ne))) hxc
  refine ⟨ht,?_,fun d hd => (claim d hd).1,fun d hd => (claim d hd).2⟩
  simpa using leaf_gap ho ht h.first h.next

/-- The unblocked contribution with the real pivot P. Every visiting
cell contains both extreme marks and lies on a divisor of g. -/
def MarkedStep (n m g d u : ℕ) (c x y P : ℤ) (B : Finset ℕ) (a : ℤ) : Prop :=
  (throughMax u (leftLimit c d) (reach P d) (rightLimit n c d) ∅ : ℤ) ≤ a ∧
  (d ∣ g → (d:ℤ) ∣ x-c → (d:ℤ) ∣ y-c →
    ∀ α i j β, Feasible m (rightLimit n c d) α i j β (reach P d) →
      i ≤ P / (d:ℤ) → i ≤ idx c d x → idx c d y ≤ j →
      corrected u m d (leftLimit c d) B α i j β (reach P d) ≤ a)

theorem visitor_marks (h : Marks F n g c x y) (ha : Aligned F c d)
    (hw : ReserveGrid.Window (cells (visitors F c d) c d) α i j β) :
    d ∣ g ∧ (d:ℤ) ∣ x-c ∧ (d:ℤ) ∣ y-c ∧ i ≤ idx c d x ∧ idx c d y ≤ j := by
  have atCell (e : Pair) (he : e ∈ cells (visitors F c d) c d) :
      d ∣ g ∧ (d:ℤ) ∣ x-c ∧ (d:ℤ) ∣ y-c ∧ e.1 ≤ idx c d x ∧ idx c d y ≤ e.2 := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp he
    have ht := visitors_sub F c d hs
    have hl := byStep_line (F:=F) Subset.rfl ht
    have hv := mem_avoids.mpr ⟨step_sub Subset.rfl d ht,(mem_avoids.mp hs).2⟩
    have hx := (mem_available.mp h.first).2 S hv
    have hy := (mem_available.mp h.last).2 S hv
    exact ⟨h.step hv hl,(ha S ht).divides hl hx,(ha S ht).divides hl hy,
      (mem_Icc.mp ((ha S ht).meets hl hx)).1,(mem_Icc.mp ((ha S ht).meets hl hy)).2⟩
  obtain ⟨e,he,hstart⟩ := hw.start
  obtain ⟨f,hf,hend⟩ := hw.finish
  rw [← hstart,← hend]
  obtain ⟨hd,hx,hy,hl,_⟩ := atCell e he
  exact ⟨hd,hx,hy,hl,(atCell f hf).2.2.2.2⟩

set_option maxHeartbeats 800000 in
/-- Restrict only the mixed alternative in the per-step estimate. The
unmixed contribution still receives the pivot-dependent reach. -/
theorem step_choice (h : Marks F n g c x y) (hf : Good F) (hb : Inside n F)
    (hc : c ∈ board n) (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hr : Right F c)
    (hp : Chosen F n m c P) (hd : 0 < d) (ha : Aligned F c d) (hu : 100 ≤ u)
    (ht : MarkedStep n m g d u c x y P B a) :
    ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      stepPrice F c B u d R ≤ a := by
  by_cases hv : (visitors F c d).Nonempty
  · obtain ⟨α,i,j,β,l,r,hw,_,feas,cut,_,_,price⟩ :=
      priced hf hb hc hm hr hp hd ha hv hu B
    obtain ⟨dv,hx,hy,low,high⟩ := visitor_marks h ha hw
    have slot := mixed_slot hf hb hc hd ha hw l r
    refine ⟨_,slot.board,slot.label,?_⟩
    rw [stepPrice,← visitors_roots F c d,Nat.cast_add]
    unfold contribution PairCells.rowsAt at price
    exact price.trans (ht.2 dv hx hy _ _ _ _ feas cut low high)
  obtain ⟨l,r,grid,_⟩ := root_bounds hb hc d
  have slot := pure_slot hf hb c hd l r
  refine ⟨_,slot.board,slot.label,?_⟩
  have he := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hv)
  have hempty := Subset.antisymm (PairCells.assigned_sub (B:=B) slot) (empty_subset _)
  have price := through_only grid (root_reach hp.common d) hu
  rw [(roots_slice F c d).count] at price
  rw [stepPrice,← visitors_roots F c d,he,Nat.add_zero,hempty,card_empty,
    Nat.cast_zero,zero_sub,mul_neg,← sub_eq_add_neg,card_image_of_injective _ (pair_inj c hd)]
  refine price.trans (le_trans ?_ ht.1)
  obtain ⟨hl,hr'⟩ := root_limits hb hd grid
  rcases grid with grid | ⟨_,rfl,rfl⟩
  · obtain ⟨e,he',hlast⟩ := grid.right
    exact through_le_max hl ((root_reach hp.common d e he').trans_eq hlast)
      (Int.ofNat_le.mpr hr') u ∅
  rw [through_zero (reach_pos hp.pos hd)]
  exact Int.natCast_nonneg _

theorem sum_steps {cap : ℕ → ℤ} (h : Marks F n g c x y) (hf : Good F) (hb : Inside n F)
    (hc : c ∈ board n) (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hr : Right F c)
    (hp : Chosen F n m c P) (ha : ∀ d ∈ live n B, Aligned F c d) (hu : 100 ≤ u)
    (ht : ∀ d ∈ live n B, MarkedStep n m g d u c x y P B (cap d)) :
    ∃ K, Legal n c B K ∧ budget F n c B u K ≤ fixedCost F n c B u + ∑ d ∈ live n B, cap d := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧ stepPrice F c B u d R ≤ cap d := by
    by_cases hd : d ∈ live n B
    · obtain ⟨R,hR⟩ := step_choice h hf hb hc hm hr hp
        (mem_Icc.mp (mem_filter.mp hd).1).1 (ha d hd) hu (ht d hd)
      exact ⟨R,fun _ => hR⟩
    exact ⟨∅,fun h' => (hd h').elim⟩
  choose K hK using one
  refine ⟨K,⟨fun d hd => (hK d hd).1,fun d hd => (hK d hd).2.1⟩,?_⟩
  unfold budget
  exact add_le_add le_rfl (sum_le_sum fun d hd => (hK d hd).2.2)

def markedOverhead (n m g u : ℕ) (c x y p : ℤ) (B : Finset ℕ) : ℤ :=
  100 * ((quota n c B : ℤ) - (blockPool n c B).card) +
    (u:ℤ) * (min (blockedCap n m B) (markedCost n m g x y p B) : ℕ)

/-- A numerical test using only board, common marks and saving. The first
flag has an aligned visitor. The other has a nonempty obstruction list. -/
structure Checks (n m g σ : ℕ) (c x y : ℤ) : Prop where
  positive : ∀ P : ℤ, 1 ≤ P → P ≤ (n:ℤ)-c-m+1 → c+P ≤ x →
    ∀ B, ListOK n m g c x y (c+P) B →
      ∃ u : ℕ, 100 ≤ u ∧ ∃ cap : ℕ → ℤ,
        (∀ d ∈ live n B, MarkedStep n m g d u c x y P B (cap d)) ∧
        markedOverhead n m g u c x y (c+P) B + (∑ d ∈ live n B, cap d) < target n m u σ
  negative : ∀ B : Finset ℕ, B.Nonempty → ListOK n m g c x y x B →
      ∃ u : ℕ, 100 ≤ u ∧ ∃ cap : ℕ → ℤ,
        (∀ d ∈ live n B, PairFlags.BareBound n d u c (cap d)) ∧
        markedOverhead n m g u c x y x B + (∑ d ∈ live n B, cap d) < target n m u σ

theorem fixed_le (h : Marks F n g c x y) (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (h1 : 1 ≤ m)
    (hp : Starts F c p) (ho : Witnessed F c B) (u : ℕ) :
    fixedCost F n c B u ≤ markedOverhead n m g u c x y p B := by
  have hB := le_min (blocked_bound hf hb hc hm h1 ho) (marked_bound h hf hb hm hp ho)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hB) (Int.natCast_nonneg u))

theorem suffice (h : Marks F n g c x y) (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hw : W ∈ avoids F c) (h3 : 3 ≤ W.card) (hm : ∀ I ∈ avoids F c, W.card ≤ I.card)
    (hr : Right F c) (hσ : (tiny F).card + (crooked (avoids F c)).card + σ ≤ n)
    (tests : Checks n W.card g σ c x y) : F.card ≤ szabo n := by
  have ho := witnessed F c (limit n W.card)
  have ht := candidate F c (limit n W.card)
  have ha := live_aligned hf hb hm (by omega)
  by_cases hne : (avoids (regular F) c).Nonempty
  · by_cases aligned : ∃ d, Aligned F c d ∧ (visitors F c d).Nonempty
    · obtain ⟨d,hd,hv⟩ := aligned
      obtain ⟨P,hp⟩ := choose_pivot hf hb hm hr hd hv
      have starts : Starts F c (c+P) := fun _ hs => (hp.common (avoids_sub _ _ hs)).1
      obtain ⟨S,hs,he⟩ := hp.attained
      have hx : c+P ≤ x := he ▸ lo_le ((mem_available.mp h.first).2 S
        (mem_avoids.mpr ⟨regular_sub _ (mem_avoids.mp hs).1,(mem_avoids.mp hs).2⟩))
      obtain ⟨u,hu,cap,step,cost⟩ := tests.positive P hp.pos hp.top hx _
        (list_ok h hb hm starts ho ht)
      obtain ⟨K,hk,hcost⟩ := sum_steps h hf hb hc hm hr hp ha hu step
      exact budget_suffices hf hb hc ho hk hw hσ hu
        ((hcost.trans (add_le_add (fixed_le h hf hb hc hm (by omega) starts ho u) le_rfl)).trans_lt cost)
    have starts : Starts F c x := by
      intro S hs
      obtain ⟨hs,hc'⟩ := mem_avoids.mp hs
      exact lo_le ((mem_available.mp h.first).2 S (mem_avoids.mpr ⟨regular_sub _ hs,hc'⟩))
    have hblocked := negative_flag hf hb hm (by omega) hne aligned
    obtain ⟨u,hu,cap,step,cost⟩ := tests.negative _ hblocked (list_ok h hb hm starts ho ht)
    obtain ⟨K,hk,hcost⟩ := PairFlags.negative_budget hf hb hc aligned ha hu step
    exact budget_suffices hf hb hc ho hk hw hσ hu
      ((hcost.trans (add_le_add (fixed_le h hf hb hc hm (by omega) starts ho u) le_rfl)).trans_lt cost)
  have sub : tiny (through F c) ⊆ tiny F := fun _ hs =>
    mem_tiny.mpr ⟨through_sub _ _ (mem_tiny.mp hs).1,(mem_tiny.mp hs).2⟩
  exact PairFlags.no_regular hf hb hc h3 hm
    ((Nat.add_le_add (Nat.add_le_add (card_le_card sub) le_rfl) le_rfl).trans hσ) hne

end
end Conjectures.Erdos272.Middle.StarLeaves
