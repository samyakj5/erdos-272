module

public import LeanNext.SpecialRoot
public import LeanNext.EmptyRootHull
public import LeanNext.IntervalCells
public import LeanNext.MissedGrids

/-!
Proposition 4.1 (prop:twentyone), twentyone.tex §§4.2–4.3, empty triple
intersection at root 166. The board and pivot are one-based.
Count ordinary intervals compatible with X, shorten every nonordinary grid
at the pivot, and use the forced-hull prices on the actual triple groups.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GridSpecial
open Finset WorstPoint TripleCore
open OrbitRoot (special)
open SpecialRoot (eligible Configuration)
open scoped BigOperators Classical
noncomputable section

variable {F G R Q A : Family} {a b c x y z p : ℤ} {d m u j v : ℕ}
  {C : Finset LowLoss.Cell}

/-! An ordinary interval meeting X = {1,11,18} starts at 1 or ends
at or beyond 11. In the first case its last position is at most 17. -/

theorem eligible_inside : Inside 21 (eligible Q p) :=
  fun _ h => mem_powerset.mp (mem_filter.mp (mem_filter.mp h).1).1

theorem eligible_pivot : Pivot (eligible Q p) p :=
  fun _ h => ⟨(mem_filter.mp h).2.1, (mem_filter.mp h).2.2.1⟩

theorem ordinary_count (hx : special ∈ Q) (left : p ≤ (m : ℤ) + 1) :
    (ordinary (eligible Q p)).card ≤ 15 + m * 11 := by
  let A := ordinary (eligible Q p)
  have atlas := IntervalCells.ordinary_atlas (eligible_inside (Q := Q) (p := p)) eligible_pivot
  let L : Pool := ({1} : Block) ×ˢ Icc (3 : ℤ) 17
  let H : Pool := Icc (2 : ℤ) ((m : ℤ) + 1) ×ˢ Icc (11 : ℤ) 21
  have bound : A.card ≤ (L ∪ H).card := by
    apply card_le_card_of_injOn (fun S => (lo S, hi S))
    · intro S hs
      have line := atlas.line hs
      have he : S ∈ eligible Q p := (mem_regular.mp (mem_byStep.mp hs).1).1
      have ht := (mem_regular.mp (mem_byStep.mp hs).1).2.2
      have hl := (mem_board.mp (eligible_inside he (lo_mem line.ne))).1
      have hr := (mem_board.mp (eligible_inside he (hi_mem line.ne))).2
      have ne : special ≠ S := fun eq => SpecialRoot.special_crooked (eq.symm ▸ line.ap)
      have adj := ((mem_filter.mp he).2.2.2 special hx).resolve_left ne
      rw [CertificateLeaf.edge_eq] at adj
      have ap : AP (special ∩ S) := adj
      have pos := (eligible_pivot he).1
      by_cases start : lo S = 1
      · have top : hi S < 18 := by
          by_contra! high
          have sub : special ⊆ S := by
            intro t h
            change t ∈ ({1,11,18} : Block) at h
            rw [mem_insert, mem_insert, mem_singleton] at h
            rw [line.interval]
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          rw [inter_eq_left.mpr sub] at ap
          exact SpecialRoot.special_crooked ap
        rw [line.interval, Int.card_Icc] at ht
        have bh : hi S ∈ Icc (3 : ℤ) 17 := mem_Icc.mpr ⟨by omega, by omega⟩
        exact mem_union_left H (mem_product.mpr ⟨mem_singleton.mpr start, bh⟩)
      obtain ⟨t, ht'⟩ := ap.ne
      obtain ⟨inX, inS⟩ := mem_inter.mp ht'
      change t ∈ ({1,11,18} : Block) at inX
      rw [mem_insert, mem_insert, mem_singleton] at inX
      have tl := lo_le inS
      have tr := le_hi inS
      have bl : lo S ∈ Icc (2 : ℤ) ((m : ℤ) + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
      have bh : hi S ∈ Icc (11 : ℤ) 21 := mem_Icc.mpr ⟨by omega, hr⟩
      exact mem_union_right L (mem_product.mpr ⟨bl, bh⟩)
    intro S hs T ht eq
    exact (atlas.line hs).ext (atlas.line ht) (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have cL : L.card = 15 := by
    rw [show L = ({1} : Block) ×ˢ Icc (3 : ℤ) 17 from rfl,
      card_product, card_singleton, Int.card_Icc]
    decide
  have cH : H.card = m * 11 := by
    unfold H
    rw [card_product, Int.card_Icc, Int.card_Icc,
      show ((m : ℤ) + 1 + 1 - 2).toNat = m by omega]
    rfl
  exact bound.trans ((card_union_le L H).trans_eq (by rw [cL, cH]))

/-- At step d, the last possible start is at grid index at most m/d.
For each earlier start one loses at least the full-grid length. -/
def stepPrice (m d : ℕ) : ℕ := (m / d) * (20 / d - 2) + (20 / d - 1)

theorem left_extent (h : MissedGrids.Layout 21 d 3 A a u j v C)
    (hp : Pivot A p) (left : p ≤ (m : ℤ) + 1) : u ≤ m / d := by
  have hj := h.common
  have base := (mem_board.mp (h.inside 0 (by omega))).1
  rw [MissedGrids.point, Nat.cast_zero, zero_mul, add_zero] at base
  obtain ⟨q, hq, zero⟩ := h.shape.begins
  have row : MissedGrids.interval a d u j q ∈ A := by
    rw [h.rows]
    exact mem_image_of_mem _ hq
  have inhabited : (MissedGrids.interval a d u j q).Nonempty :=
    ⟨MissedGrids.point a d u, (MissedGrids.point_interval h.pos).mpr
      (by unfold LowLoss.covers; omega)⟩
  obtain ⟨t, ht, eq⟩ := MissedGrids.mem_segment.mp (lo_mem inhabited)
  have hstart := (MissedGrids.point_strict a h.pos).monotone (show u ≤ t by omega)
  rw [eq] at hstart
  have low := hstart.trans (hp row).1
  unfold MissedGrids.point at low
  apply (Nat.le_div_iff_mul_le h.pos).mpr
  have cast : ((u * d : ℕ) : ℤ) ≤ m := by rw [Nat.cast_mul]; omega
  exact_mod_cast cast

theorem step_count (h : MissedGrids.Layout 21 d 3 A a u j v C)
    (hp : Pivot A p) (left : p ≤ (m : ℤ) + 1) : A.card ≤ stepPrice m d := by
  have hu := left_extent h hp left
  have room : u + j + v ≤ 1 + 20 / d := h.room
  let L := range (m / d) ×ˢ range (20 / d - 2)
  let H := ({m / d} : Finset ℕ) ×ˢ range (20 / d - 1)
  have bound : C.card ≤ (L ∪ H).card := by
    apply card_le_card_of_injOn (fun q : LowLoss.Cell =>
      (m / d - u + q.1, j + (q.1 + q.2) - 3))
    · intro q hq
      obtain ⟨hl, hr, len⟩ := h.shape.fit q hq
      unfold LowLoss.diag at len
      by_cases eq : q.1 = u
      · have start : m / d - u + q.1 = m / d := by omega
        have len' : j + (q.1 + q.2) - 3 < 20 / d - 1 := by omega
        exact mem_union_right L (mem_product.mpr
          ⟨mem_singleton.mpr start, mem_range.mpr len'⟩)
      have start : m / d - u + q.1 < m / d := by omega
      have len' : j + (q.1 + q.2) - 3 < 20 / d - 2 := by omega
      exact mem_union_left H (mem_product.mpr
        ⟨mem_range.mpr start, mem_range.mpr len'⟩)
    intro q hq t ht eq
    have hq' := (h.shape.fit q hq).2.2
    have ht' := (h.shape.fit t ht).2.2
    unfold LowLoss.diag at hq' ht'
    have hl : m / d - u + q.1 = m / d - u + t.1 := congrArg Prod.fst eq
    have hr : j + (q.1 + q.2) - 3 = j + (t.1 + t.2) - 3 := congrArg Prod.snd eq
    exact Prod.ext (by omega) (by omega)
  rw [h.count]
  refine bound.trans ((card_union_le L H).trans_eq ?_)
  simp only [L, H, card_product, card_range, card_singleton, one_mul, stepPrice]

def stepSum (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => stepSum m k + stepPrice m (k+2)

theorem stepSum_sum (m k : ℕ) :
    stepSum m k = ∑ d ∈ Icc 2 (k+1), stepPrice m d := by
  induction k with
  | zero => simp [stepSum]
  | succ k ih => rw [sum_Icc_succ_top (by omega), stepSum, ih]

/-- A uniform bound on every feasible choice of the regular rows. -/
theorem regular_count (hx : special ∈ Q) (left : p ≤ (m : ℤ) + 1)
    (sub : R ⊆ regular (eligible Q p)) (hg : Good R) :
    R.card ≤ 15 + m * 11 + stepSum m 9 := by
  let E := eligible Q p
  let V := R.filter fun S => step S ≠ 1
  have initial : R.card ≤ (ordinary E).card + V.card := by
    apply count_union
    intro S hs
    by_cases he : step S = 1
    · exact .inl (mem_byStep.mpr ⟨sub hs, he⟩)
    exact .inr (mem_filter.mpr ⟨hs, he⟩)
  have ord : (ordinary E).card ≤ 15 + m * 11 := ordinary_count hx left
  refine initial.trans (Nat.add_le_add ord ?_)
  have inside : Inside 21 E := eligible_inside
  have cover : V.card ≤ ∑ d ∈ Icc 2 10, (byStep R d).card := by
    apply count_cover (byStep R)
    intro S hs
    obtain ⟨hs, ne⟩ := mem_filter.mp hs
    obtain ⟨he, ap, len⟩ := mem_regular.mp (sub hs)
    have pos := ap.line.pos
    have width := (ap.line.bounds (inside he)).2.2
    have := Nat.mul_le_mul_right (step S) (show 2 ≤ S.card - 1 by omega)
    exact ⟨step S, mem_Icc.mpr ⟨by omega, by omega⟩, mem_byStep.mpr ⟨hs, rfl⟩⟩
  rw [stepSum_sum]
  refine cover.trans (sum_le_sum ?_)
  intro d _
  by_cases ne : (byStep R d).Nonempty
  · have ae : byStep R d ⊆ E := step_sub sub d
    have line : ∀ S ∈ byStep R d, Line S d := fun _ h => byStep_line sub h
    have len : ∀ S ∈ byStep R d, 3 ≤ S.card :=
      fun _ h => (mem_regular.mp (sub (mem_byStep.mp h).1)).2.2
    obtain ⟨a, u, j, v, C, h⟩ := MissedGrids.layout (hg.sub (byStep_sub R d))
      (inside.sub ae) ne line len
    exact step_count h (p := p) (fun _ hs => eligible_pivot (ae hs)) left
  rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
  exact Nat.zero_le _

theorem regular_four (hx : special ∈ Q) (left : p ≤ 4)
    (sub : R ⊆ regular (eligible Q p)) (hg : Good R) : R.card ≤ 87 :=
  (regular_count (m := 3) hx (by omega) sub hg).trans (by decide)

theorem regular_five (hx : special ∈ Q) (left : p ≤ 5)
    (sub : R ⊆ regular (eligible Q p)) (hg : Good R) : R.card ≤ 109 :=
  (regular_count (m := 4) hx (by omega) sub hg).trans (by decide)

/-! The cap in the seven first-hit classes, with omission of the last
class in the four-triple case. Q can include additional required rows. -/

def seven (Q : Family) (a b c x y z : ℤ) : ℕ :=
  EmptyRootHull.cap 21 Q a b ∅ + (EmptyRootHull.cap 21 Q a c {b} +
    (EmptyRootHull.cap 21 Q b c {a} + (EmptyRootHull.cap 21 Q a x {b,c} +
    (EmptyRootHull.cap 21 Q b y {a,c} + (EmptyRootHull.cap 21 Q c z {a,b} +
    (if x = z then 0 else EmptyRootHull.cap 21 Q x z {a,b,c}))))))

theorem seven_price (hf : Good F) (hb : Inside 21 F) (gs : G ⊆ F) (qs : Q ⊆ F)
    (f : TripleCore.Frame G a b c x y z) (ht : TripleCase G a b c x y z) :
    (crooked F).card ≤ seven Q a b c x y z := by
  have ff := f.enlarge gs
  obtain ⟨ha, hb', hc⟩ := ff.points hb
  have price := fun {s t : ℤ} {D : Block} (off : D ⊆ board 21) (ne : s ≠ t) =>
    EmptyRootHull.cap_price hf hb (by decide) qs off ne
  have p1 := price (empty_subset (board 21)) f.ab
  have p2 := price (singleton_subset_iff.mpr hb') f.ac
  have p3 := price (singleton_subset_iff.mpr ha) f.bc
  have p4 := price (insert_subset hb' (singleton_subset_iff.mpr hc)) f.ox.1.symm
  have p5 := price (insert_subset ha (singleton_subset_iff.mpr hc)) f.oy.2.1.symm
  have p6 := price (insert_subset ha (singleton_subset_iff.mpr hb')) f.oz.2.2.symm
  have last : Cost F (fun S => a ∉ S ∧ b ∉ S ∧ c ∉ S)
      (if x = z then 0 else EmptyRootHull.cap 21 Q x z {a,b,c}) := by
    intro H hh miss
    by_cases he : x = z
    · have root : ({a,b,c} : Block) ∈ F := by
        rcases ht.2 with h | h | h
        · exact gs h.2.2.2
        · exact (h.2.2 he).elim
        exact (h.2.2.1 he).elim
      have h0 : H = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro S hs
        obtain ⟨sa, sb, sc⟩ := miss S hs
        exact sc (((hit_three hf root (mem_crooked.mp (hh hs)).1).resolve_left sa).resolve_left sb)
      rw [h0, card_empty]
      exact Nat.zero_le _
    rw [ite_eq_right he]
    have full : ({a,b,c} : Block) ⊆ board 21 :=
      insert_subset ha (insert_subset hb' (singleton_subset_iff.mpr hc))
    apply price full he H hh
    intro S hs
    obtain ⟨sa, sb, sc⟩ := miss S hs
    have hS := (mem_crooked.mp (hh hs)).1
    have sx := ((hit_three hf (gs ht.1) hS).resolve_left sb).resolve_left sc
    have sz := ((hit_three hf ff.third hS).resolve_left sa).resolve_left sb
    exact ⟨sx, sz, by simp [sa, sb, sc]⟩
  have total := p1.join (p2.join (p3.join (p4.join (p5.join (p6.join last)))))
  apply total (crooked F) Subset.rfl
  intro S hS
  have hs := (mem_crooked.mp hS).1
  by_cases sa : a ∈ S
  · by_cases sb : b ∈ S
    · exact .inl ⟨sa, sb, by simp⟩
    right
    by_cases sc : c ∈ S
    · exact .inl ⟨sa, sc, by simp [sb]⟩
    have sx := ((hit_three hf (gs ht.1) hs).resolve_left sb).resolve_left sc
    exact .inr (.inr (.inl ⟨sa, sx, by simp [sb, sc]⟩))
  right
  right
  by_cases sb : b ∈ S
  · by_cases sc : c ∈ S
    · exact .inl ⟨sb, sc, by simp [sa]⟩
    have sy := ((hit_three hf ff.second hs).resolve_left sa).resolve_left sc
    exact .inr (.inr (.inl ⟨sb, sy, by simp [sa, sc]⟩))
  right
  right
  right
  by_cases sc : c ∈ S
  · have sz := ((hit_three hf ff.third hs).resolve_left sa).resolve_left sb
    exact .inl ⟨sc, sz, by simp [sa, sb]⟩
  exact .inr ⟨sa, sb, sc⟩

theorem cap_le (Q : Family) (a b : ℤ) (D : Block) :
    EmptyRootHull.cap 21 Q a b D ≤ 21 - (D.card + 2) :=
  min'_le _ _ (mem_insert_self ..)

/-- Four prescribed triples use only the first six groups. -/
theorem four_price (f : TripleCore.Frame G a b c x y z) (ht : TripleCase G a b c x y z)
    (four : G.card = 4) (Q : Family) : seven Q a b c x y z ≤ 106 := by
  have same : x = z := by
    rcases ht.2 with h | h | h
    · exact h.2.1.trans h.2.2.1
    · exact False.elim (by have := h.1; omega)
    exact False.elim (by have := h.1; omega)
  have h1 := cap_le Q a b ∅
  have h2 := cap_le Q a c {b}
  have h3 := cap_le Q b c {a}
  have h4 := cap_le Q a x {b,c}
  have h5 := cap_le Q b y {a,c}
  have h6 := cap_le Q c z {a,b}
  rw [card_empty] at h1
  rw [card_singleton] at h2 h3
  rw [show ({b,c} : Block).card = 2 by simp [f.bc]] at h4
  rw [show ({a,c} : Block).card = 2 by simp [f.ac]] at h5
  rw [show ({a,b} : Block).card = 2 by simp [f.ab]] at h6
  rw [seven, ite_eq_left same]
  omega

/-- A required-row comparison. Additional progressions in R may be used as
splitters at no extra charge. Taking just X and G is also valid. -/
def Paid (G R : Family) : Prop :=
  ∃ a b c x y z, TripleCore.Frame G a b c x y z ∧ TripleCase G a b c x y z ∧
    ∃ Q ⊆ insert special G ∪ R, R.card + seven Q a b c x y z ≤ 216

theorem paid_four (cfg : Configuration G p) (four : G.card = 4) (low : R.card ≤ 110) :
    Paid G R := by
  obtain ⟨a,b,c,x,y,z,f,shape⟩ := cfg.form
  have bound := four_price f shape four (insert special G ∪ R)
  exact ⟨a,b,c,x,y,z,f,shape,_,Subset.rfl,by omega⟩

private theorem adjoining (base : Good Q) (extra : Good R)
    (sub : R ⊆ eligible Q p) : Good (Q ∪ R) := by
  have cross (S T : Block) (hs : S ∈ Q) (ht : T ∈ R) (ne : S ≠ T) : AP (S ∩ T) := by
    have e := ((mem_filter.mp (sub ht)).2.2.2 S hs).resolve_left ne
    rw [CertificateLeaf.edge_eq] at e
    exact e
  intro S hs T ht ne
  rcases mem_union.mp hs with h | h <;> rcases mem_union.mp ht with k | k
  · exact base h k ne
  · exact cross S T h k ne
  · rw [inter_comm]
    exact cross T S k h ne.symm
  exact extra h k ne

/-- Exact residual obligation from SpecialRoot.GridChecks. -/
def Residual (G : Family) (p : ℤ) (R : Family) : Prop :=
  ∃ b : ℕ, R.card + (crooked (insert special G)).card + b ≤ 216 ∧
    CliqueBranch.Upper CertificateLeaf.edge (SpecialRoot.remaining G p R) b

/-- Reconstitute a family from an arbitrary residual clique. This justifies
applying the seven prices on a family that contains all the forced rows. -/
theorem paid_bound (cfg : Configuration G p) (sub : R ⊆ regular (eligible (insert special G) p))
    (hg : Good R) (paid : Paid G R) : Residual G p R := by
  obtain ⟨a,b,c,x,y,z,f,shape,Q,qs,budget⟩ := paid
  let U := insert special G ∪ R
  let W := crooked (insert special G)
  have gs : G ⊆ U := fun _ h => mem_union_left R (mem_insert_of_mem h)
  have re : R ⊆ eligible (insert special G) p := sub.trans (regular_sub _)
  have good : Good U := adjoining cfg.good hg re
  have inside : Inside 21 U := by
    intro S hs
    rcases mem_union.mp hs with h | h
    · exact cfg.inside h
    exact eligible_inside (re h)
  have ws : W ⊆ crooked U := by
    intro S hs
    obtain ⟨h, na⟩ := mem_crooked.mp hs
    exact mem_crooked.mpr ⟨mem_union_left R h, na⟩
  have cost := (card_le_card ws).trans (seven_price good inside gs qs f shape)
  refine ⟨seven Q a b c x y z - W.card, ?_, ?_⟩
  · change R.card + W.card + _ ≤ 216
    omega
  intro K sk clique
  rw [CertificateLeaf.edge_eq] at clique
  have ke : K ⊆ eligible U p :=
    fun _ hk => (mem_crooked.mp (mem_sdiff.mp (sk hk)).1).1
  have allGood : Good (U ∪ K) := adjoining good clique ke
  have allInside : Inside 21 (U ∪ K) := by
    intro S hs
    rcases mem_union.mp hs with h | h
    · exact inside h
    exact eligible_inside (ke h)
  have ks : W ∪ K ⊆ crooked (U ∪ K) := by
    intro S hs
    rcases mem_union.mp hs with h | h
    · obtain ⟨h, na⟩ := mem_crooked.mp (ws h)
      exact mem_crooked.mpr ⟨mem_union_left K h, na⟩
    exact mem_crooked.mpr ⟨mem_union_right U h, (mem_crooked.mp (mem_sdiff.mp (sk h)).1).2⟩
  have sep : Disjoint W K :=
    disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (sk k)).2 h)
  have price := (card_le_card ks).trans (seven_price allGood allInside
    (gs.trans subset_union_left) (qs.trans subset_union_left) f shape)
  rw [card_union_of_disjoint sep] at price
  omega

/-- Remaining checks exclude pivots 1 through 4 unconditionally. Pivot 5
requires a three-triple obstruction. With four triples the regular count
must exceed 110. At every pivot remove all instances covered by hull prices. -/
theorem reduction
    (hard : ∀ (G : Family) (p : ℤ), Configuration G p → 5 ≤ p → (p = 5 → G.card = 3) →
      ∀ R ⊆ regular (eligible (insert special G) p),
        Good R → regular (insert special G) ⊆ R → 95 ≤ R.card →
        (G.card = 4 → 111 ≤ R.card) → ¬ Paid G R → Residual G p R) :
    SpecialRoot.GridChecks := by
  intro G p cfg R sub good must low
  by_cases paid : Paid G R
  · exact paid_bound cfg sub good paid
  have hx : special ∈ insert special G := mem_insert_self ..
  have high (four : G.card = 4) : 111 ≤ R.card := by
    by_contra! lt
    exact paid (paid_four cfg four (by omega))
  have left : 5 ≤ p := by
    by_contra! lt
    have := regular_four hx (by omega : p ≤ 4) sub good
    omega
  have atFive (eq : p = 5) : G.card = 3 := by
    have l := cfg.lower
    have u := cfg.upper
    have h := regular_five hx eq.le sub good
    by_contra ne
    have := high (by omega)
    omega
  exact hard G p cfg left atFive R sub good must low high paid

end
end Conjectures.Erdos272.Middle.GridSpecial
