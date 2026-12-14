module

public import Lean272.RankOverlap

/-! Lemma 8.4 (lem:compressed), middle.tex 114–176, v3.7.2.
From absence of a proper split at sizes 2 through k−2, prove the
progression inequality and the column saving in the rank inequality.
We allow intermediate intersections, including in the first witness case.
The positive definiteness of the compressed row Gram matrix is separate. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.Compressed
open Finset WitnessSplit RankOverlap
open scoped BigOperators Classical
noncomputable section

variable {n k d : ℕ} {F : Family} {S T U I : Block} {x y : ℤ}

/-- Column of a position in the incidence matrix of the k-level. -/
def column (F : Family) (k : ℕ) (x : ℤ) : Family :=
  (level F k).filter fun X => x ∈ X

/-- Keep at most one column per incidence pattern. This includes the
empty pattern if there is an unused position on the board. -/
def columns (F : Family) (n k : ℕ) : Finset Family :=
  (board n).image (column F k)

def fiber (F : Family) (n k : ℕ) (a : Family) : Block :=
  (board n).filter fun z => column F k z = a

theorem column_eq (ns : ¬ SplitByLevel F k I) (hx : x ∈ I) (hy : y ∈ I) :
    column F k x = column F k y := by
  have shared (A : Block) (ha : A ∈ level F k) (hit : (I ∩ A).Nonempty) : I ⊆ A := by
    have le : I.card ≤ (I ∩ A).card :=
      le_of_not_gt (fun h => ns ⟨A, ha, card_pos.mpr hit, h⟩)
    have e : I ∩ A = I := eq_of_subset_of_card_le inter_subset_left le
    exact fun z hz => (mem_inter.mp (show z ∈ I ∩ A from e.symm ▸ hz)).2
  ext A
  simp only [column, mem_filter]
  exact ⟨fun ⟨ha, h⟩ => ⟨ha, shared A ha ⟨x, mem_inter.mpr ⟨hx,h⟩⟩ hy⟩,
         fun ⟨ha, h⟩ => ⟨ha, shared A ha ⟨y, mem_inter.mpr ⟨hy,h⟩⟩ hx⟩⟩

/-- Such an overlap is an entire column class, not just a subset of it. -/
theorem fiber_of_overlap (inside : Inside n F)
    (hs : S ∈ level F k) (ht : T ∈ level F k)
    (ns : ¬ SplitByLevel F k (S ∩ T)) (hx : x ∈ S ∩ T) :
    fiber F n k (column F k x) = S ∩ T := by
  ext z
  rw [fiber, mem_filter]
  constructor
  · rintro ⟨_, he⟩
    have keep (A : Block) (ha : A ∈ level F k) (h : x ∈ A) : z ∈ A := by
      have hm : A ∈ column F k z := by rw [he]; exact mem_filter.mpr ⟨ha,h⟩
      exact (mem_filter.mp hm).2
    exact mem_inter.mpr ⟨keep S hs (mem_inter.mp hx).1, keep T ht (mem_inter.mp hx).2⟩
  · intro hz
    exact ⟨inside (mem_level.mp hs).1 (mem_inter.mp hz).1, column_eq ns hz hx⟩

/-- Compressed rows indexed by their column patterns. -/
def row (F : Family) (k : ℕ) (S : Block) : Finset Family :=
  S.image (column F k)

theorem row_inter (hs : S ∈ level F k) :
    row F k (S ∩ T) = row F k S ∩ row F k T := by
  ext a
  simp only [row, mem_inter, mem_image]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨⟨z,hz,rfl⟩, ⟨z,hz',rfl⟩⟩
  · rintro ⟨⟨w,hw,rfl⟩, ⟨z,hz,e⟩⟩
    have hm : S ∈ column F k z := by rw [e]; exact mem_filter.mpr ⟨hs,hw⟩
    exact ⟨z, ⟨(mem_filter.mp hm).2,hz⟩, e⟩

/-- Every pair of distinct compressed rows intersects in a single
column, unless the original overlap is a window of length k−1. -/
theorem row_inter_one (good : Good F) (ns : Unsplit F k)
    (hs : S ∈ level F k) (ht : T ∈ level F k) (ne : S ≠ T)
    (small : (S ∩ T).card ≤ k - 2) :
    (row F k S ∩ row F k T).card = 1 := by
  rw [← row_inter hs]
  obtain ⟨z,hz⟩ := (good (mem_level.mp hs).1 (mem_level.mp ht).1 ne).ne
  have no : ¬ SplitByLevel F k (S ∩ T) := by
    rintro ⟨V,hv,lo,hi⟩
    exact ns S hs T ht ne (by omega) small ⟨V,hv,lo,hi⟩
  apply card_eq_one.mpr
  refine ⟨column F k z, ?_⟩
  ext a
  rw [row, mem_image, mem_singleton]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact column_eq no hw hz
  · rintro rfl
    exact ⟨z,hz,rfl⟩

def atStep (F : Family) (k d : ℕ) : Family :=
  (level F k).filter fun X => Line X d

def regularRows (F : Family) (k : ℕ) : Family :=
  (level F k).filter AP

def steps (n k : ℕ) : Finset ℕ := Icc 1 ((n - 1) / (k - 1))

def tripleSteps (F : Family) (n k : ℕ) : Finset ℕ :=
  (steps n k).filter fun j => (atStep F k j).card = 3

private theorem width_eq (hs : S ∈ atStep F k d) (ht : T ∈ atStep F k d) :
    hi S - lo S = hi T - lo T := by
  obtain ⟨s, ls⟩ := mem_filter.mp hs
  obtain ⟨t, lt⟩ := mem_filter.mp ht
  rw [ls.width, lt.width, (mem_level.mp s).2, (mem_level.mp t).2]

private theorem same_start (hs : S ∈ atStep F k d) (ht : T ∈ atStep F k d)
    (eq : lo S = lo T) : S = T := by
  have hw := width_eq hs ht
  exact (mem_filter.mp hs).2.ext (mem_filter.mp ht).2 eq (by omega)

private theorem endpoints (good : Good F) (hs : S ∈ atStep F k d)
    (ht : T ∈ atStep F k d) (lt : lo S < lo T) : lo T ∈ S ∧ hi S ∈ T := by
  have hw := width_eq hs ht
  obtain ⟨s, ls⟩ := mem_filter.mp hs
  obtain ⟨t, lT⟩ := mem_filter.mp ht
  obtain ⟨z,hzs,hzt⟩ := good.meets (mem_level.mp s).1 (mem_level.mp t).1
    (fun e => lt.ne (congrArg lo e))
  have h := (lo_le hzt).trans (le_hi hzs)
  exact ⟨(ls.mem_iff hzs).mpr ⟨lt.le,h,lT.divides hzt (lo_mem lT.ne)⟩,
    (lT.mem_iff hzt).mpr ⟨h,by omega,ls.divides hzs (hi_mem ls.ne)⟩⟩

private theorem split_size (good : Good F) (ns : Unsplit F k)
    (hs : S ∈ level F k) (ht : T ∈ level F k) (ne : S ≠ T)
    (hu : U ∈ level F k) (hx : x ∈ S ∩ T) (hy : y ∈ S ∩ T)
    (yes : x ∈ U) (no : y ∉ U) : (S ∩ T).card = k - 1 := by
  have lt : (S ∩ T ∩ U).card < (S ∩ T).card := by
    apply card_lt_card
    exact ⟨inter_subset_left, fun sub => no (mem_inter.mp (sub hy)).2⟩
  have pos : 0 < (S ∩ T ∩ U).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,yes⟩⟩
  have bound := (level_overlap good hs ht ne).2
  by_contra neq
  exact ns S hs T ht ne (by omega) (by omega) ⟨U,hu,pos,lt⟩

/-- The middle row splits neither adjacent overlap. The opposite
extreme does, so both adjacent pairs must share k−1 points. -/
theorem adjacent (good : Good F) (ns : Unsplit F k)
    (hs : S ∈ atStep F k d) (ht : T ∈ atStep F k d) (hu : U ∈ atStep F k d)
    (a : lo S < lo T) (b : lo T < lo U) :
    (S ∩ T).card = k - 1 ∧ (T ∩ U).card = k - 1 := by
  have st := endpoints good hs ht a
  have tu := endpoints good ht hu b
  have su := endpoints good hs hu (a.trans b)
  have hw := width_eq hs ht
  obtain ⟨s,ls⟩ := mem_filter.mp hs
  obtain ⟨t,lt⟩ := mem_filter.mp ht
  obtain ⟨u,lu⟩ := mem_filter.mp hu
  constructor
  · exact split_size good ns s t (fun e => a.ne (congrArg lo e)) u
      (mem_inter.mpr ⟨su.1,tu.1⟩) (mem_inter.mpr ⟨st.1,lo_mem lt.ne⟩)
      (lo_mem lu.ne) (fun h => b.not_ge (lo_le h))
  · exact split_size good ns t u (fun e => b.ne (congrArg lo e)) s
      (mem_inter.mpr ⟨st.2,su.2⟩) (mem_inter.mpr ⟨hi_mem lt.ne,tu.2⟩)
      (hi_mem ls.ne) (fun h => by have := le_hi h; omega)

private theorem drop_start (hs : S ∈ atStep F k d) (lt : lo S < lo T)
    (size : (S ∩ T).card = k - 1) : S ∩ T = S.erase (lo S) := by
  have sub : S ∩ T ⊆ S.erase (lo S) := by
    intro z h
    obtain ⟨hz,hz'⟩ := mem_inter.mp h
    exact mem_erase.mpr ⟨fun e => by have := lo_le hz'; omega, hz⟩
  apply eq_of_subset_of_card_le sub
  rw [card_erase_of_mem (lo_mem (mem_filter.mp hs).2.ne),
    (mem_level.mp (mem_filter.mp hs).1).2]
  exact size.ge

/-- The outer rows of an ordered triple meet in exactly k−2 points. -/
theorem outer_size (good : Good F) (ns : Unsplit F k)
    (hs : S ∈ atStep F k d) (ht : T ∈ atStep F k d) (hu : U ∈ atStep F k d)
    (a : lo S < lo T) (b : lo T < lo U) : (S ∩ U).card = k - 2 := by
  obtain ⟨left,right⟩ := adjacent good ns hs ht hu a b
  have drop := drop_start hs a left
  have drop' := drop_start ht b right
  have eq : S ∩ U = (S ∩ T).erase (lo T) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hS,hU⟩ := mem_inter.mp hz
      have low := lo_le hU
      refine mem_erase.mpr ⟨by omega, ?_⟩
      rw [drop]
      exact mem_erase.mpr ⟨by omega,hS⟩
    · intro hz
      obtain ⟨hne,h⟩ := mem_erase.mp hz
      obtain ⟨hS,hT⟩ := mem_inter.mp h
      have hz' : z ∈ T ∩ U := by rw [drop']; exact mem_erase.mpr ⟨hne,hT⟩
      exact mem_inter.mpr ⟨hS,(mem_inter.mp hz').2⟩
  have hit := (endpoints good hs ht a).1
  rw [eq, card_erase_of_mem (mem_inter.mpr ⟨hit,lo_mem (mem_filter.mp ht).2.ne⟩), left]
  omega

private theorem ordered_three (many : 3 ≤ (atStep F k d).card) :
    ∃ S ∈ atStep F k d, ∃ T ∈ atStep F k d, ∃ U ∈ atStep F k d,
      lo S < lo T ∧ lo T < lo U ∧
      ∀ V ∈ atStep F k d, lo S ≤ lo V ∧ lo V ≤ lo U := by
  have h : (atStep F k d).Nonempty := card_pos.mp (by omega)
  obtain ⟨A,ha,hmin⟩ := exists_min_image _ lo h
  obtain ⟨C,hc,hmax⟩ := exists_max_image _ lo h
  have htwo : 2 ≤ ((atStep F k d).erase A).card := by
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨B,hb',bc⟩ := exists_mem_ne htwo C
  obtain ⟨ba,hb⟩ := mem_erase.mp hb'
  exact ⟨A,ha,B,hb,C,hc,
    lt_of_le_of_ne (hmin B hb) (fun e => ba (same_start hb ha e.symm)),
    lt_of_le_of_ne (hmax B hb) (fun e => bc (same_start hb hc e)),
    fun V hv => ⟨hmin V hv,hmax V hv⟩⟩

/-- A fourth start would turn an adjacent pair of an ordered triple
into the outer pair of another triple. -/
theorem step_cap (good : Good F) (ns : Unsplit F k) (hk : 5 ≤ k) (d : ℕ) :
    (atStep F k d).card ≤ 3 := by
  by_contra! big
  obtain ⟨A,ha,B,hb,C,hc,ab,bc,mm⟩ := ordered_three big.le
  obtain ⟨left, right⟩ := adjacent good ns ha hb hc ab bc
  have sub : atStep F k d ⊆ ({A,B,C} : Family) := by
    intro D hd
    obtain ⟨loD,hiD⟩ := mm D hd
    simp only [mem_insert,mem_singleton]
    rcases lt_trichotomy (lo D) (lo B) with h|h|h
    · left
      rcases loD.eq_or_lt with e|u
      · exact same_start hd ha e.symm
      have := outer_size good ns ha hd hb u h
      omega
    · exact Or.inr (Or.inl (same_start hd hb h))
    · right; right
      rcases hiD.eq_or_lt with e|u
      · exact same_start hd hc e
      have := outer_size good ns hb hd hc h u
      omega
  apply big.not_ge
  apply (card_le_card sub).trans
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact (card_singleton _).le

/-- The entire column fiber arising at a triple step has that same
step. This identifies the step even if there are unrelated repeated
columns elsewhere on the board. -/
theorem triple_fiber (good : Good F) (inside : Inside n F) (ns : Unsplit F k)
    (hk : 5 ≤ k) (many : 3 ≤ (atStep F k d).card) :
    ∃ a ∈ columns F n k, (fiber F n k a).card = k - 2 ∧ step (fiber F n k a) = d := by
  obtain ⟨A,ha,B,hb,C,hc,ab,bc,_⟩ := ordered_three many
  have size := outer_size good ns ha hb hc ab bc
  have large : 2 ≤ (A ∩ C).card := by omega
  obtain ⟨a,la⟩ := mem_filter.mp ha
  obtain ⟨c,lc⟩ := mem_filter.mp hc
  have ne : A ≠ C := fun e => (ab.trans bc).ne (congrArg lo e)
  obtain ⟨z,hz⟩ := (good (mem_level.mp a).1 (mem_level.mp c).1 ne).ne
  have line : Line (A ∩ C) d := by
    simpa using la.inter lc ⟨z,hz⟩
  have eq := fiber_of_overlap inside a c (ns A a C c ne large size.le) hz
  have zboard := inside (mem_level.mp a).1 (mem_inter.mp hz).1
  refine ⟨column F k z,mem_image.mpr ⟨z,zboard,rfl⟩,?_⟩
  rw [eq]
  exact ⟨size,line.step_eq large⟩

/-- Double counting by a finite key. -/
private theorem grouped {α β : Type*} [DecidableEq β] (A : Finset α)
    (B : Finset β) (f : α → β) (inB : ∀ x ∈ A, f x ∈ B) :
    (∑ y ∈ B, (A.filter fun x => f x = y).card) = A.card := by
  calc
    _ = ∑ y ∈ B, ∑ x ∈ A, if f x = y then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro y _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    _ = ∑ _x ∈ A, (1 : ℕ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      simp [inB x hx]
    _ = A.card := by rw [sum_const, smul_eq_mul, mul_one]

private theorem counted {α : Type*} (A : Finset α) (P : α → Prop) [DecidablePred P]
    (b w : ℕ) :
    (∑ a ∈ A, (b + if P a then w else 0)) = A.card * b + (A.filter P).card * w := by
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]

/-- The board supports at most n−(k−3)u distinct columns. Each triple
step forces a fiber with k−2 positions. Different steps force different
fibers since the step can be recovered from the fiber. -/
theorem column_saving (good : Good F) (inside : Inside n F)
    (ns : Unsplit F k) (hk : 5 ≤ k) :
    (columns F n k).card + (k - 3) * (tripleSteps F n k).card ≤ n := by
  let heavy : Family → Prop := fun a => (fiber F n k a).card = k - 2
  let C := columns F n k
  have sub : tripleSteps F n k ⊆ (C.filter heavy).image (fun a => step (fiber F n k a)) := by
    intro j hj
    have many : 3 ≤ (atStep F k j).card := (mem_filter.mp hj).2.ge
    obtain ⟨a,ha,sz,st⟩ := triple_fiber good inside ns hk many
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,sz⟩,st⟩
  have number : (tripleSteps F n k).card ≤ (C.filter heavy).card :=
    (card_le_card sub).trans card_image_le
  have total : (∑ a ∈ C, (fiber F n k a).card) = n := by
    exact (grouped (board n) C (column F k)
      (fun z hz => mem_image.mpr ⟨z,hz,rfl⟩)).trans (card_board n)
  calc
    _ ≤ C.card + (k - 3) * (C.filter heavy).card :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ number) _
    _ = ∑ a ∈ C, (1 + if heavy a then k - 3 else 0) := by
      rw [counted C heavy 1 (k - 3), mul_one, Nat.mul_comm (k - 3)]
    _ ≤ ∑ a ∈ C, (fiber F n k a).card := by
      apply sum_le_sum
      intro a ha
      by_cases h : heavy a
      · rw [ite_eq_left h]
        change (fiber F n k a).card = k - 2 at h
        omega
      · rw [ite_eq_right h, add_zero]
        obtain ⟨z,hz,eq⟩ := mem_image.mp ha
        exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,eq⟩⟩
    _ = n := total

/-- Second conclusion of Lemma 8.4 on the actual k-level, including
the cases of no regular rows and a single regular row. -/
theorem progression_bound (good : Good F) (inside : Inside n F)
    (ns : Unsplit F k) (hk : 5 ≤ k) :
    (regularRows F k).card ≤ 2 * ((n - 1) / (k - 1)) + (tripleSteps F n k).card := by
  have range_ok (X : Block) (hx : X ∈ regularRows F k) : step X ∈ steps n k := by
    obtain ⟨h,ap⟩ := mem_filter.mp hx
    obtain ⟨hxF,sz⟩ := mem_level.mp h
    have w := (ap.line.bounds (inside hxF)).2.2
    rw [sz,Nat.mul_comm] at w
    exact mem_Icc.mpr ⟨ap.line.pos,(Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr (by omega)⟩
  have part (j : ℕ) :
      ((regularRows F k).filter fun X => step X = j) = atStep F k j := by
    ext X
    constructor
    · intro hx
      obtain ⟨h,e⟩ := mem_filter.mp hx
      obtain ⟨s,ap⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨s,e ▸ ap.line⟩
    · intro hx
      obtain ⟨s,line⟩ := mem_filter.mp hx
      have sz := (mem_level.mp s).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨s,line.ap⟩,line.step_eq (by omega)⟩
  have total := grouped (regularRows F k) (steps n k) step range_ok
  calc
    _ = ∑ j ∈ steps n k, (atStep F k j).card := by
      simp_rw [part] at total
      exact total.symm
    _ ≤ ∑ j ∈ steps n k, (2 + if (atStep F k j).card = 3 then 1 else 0) := by
      apply sum_le_sum
      intro j _
      have := step_cap good ns hk j
      split <;> omega
    _ = 2 * ((n - 1) / (k - 1)) + (tripleSteps F n k).card := by
      rw [counted (steps n k) (fun j => (atStep F k j).card = 3) 2 1, mul_one]
      have len : (steps n k).card = (n - 1) / (k - 1) := by
        simp [steps, Nat.card_Icc]
      unfold tripleSteps
      rw [len,Nat.mul_comm _ 2]

/-- Compressing an incidence matrix loses no membership information. -/
theorem mem_row (hs : S ∈ level F k) : column F k x ∈ row F k S ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨z,hz,eq⟩ := mem_image.mp h
    have hm : S ∈ column F k x := by rw [← eq]; exact mem_filter.mpr ⟨hs,hz⟩
    exact (mem_filter.mp hm).2
  · exact fun h => mem_image.mpr ⟨x,h,rfl⟩

theorem two_classes (good : Good F) (hs : S ∈ level F k) (ht : T ∈ level F k)
    (ne : S ≠ T) : 2 ≤ (row F k S).card := by
  by_contra! small
  have one : (row F k S).card ≤ 1 := by omega
  obtain ⟨z,hz,hz'⟩ := good.meets (mem_level.mp hs).1 (mem_level.mp ht).1 ne
  have sub : S ⊆ T := by
    intro w hw
    have e : column F k w = column F k z := card_le_one.mp one _
      ((mem_row hs).mpr hw) _ ((mem_row hs).mpr hz)
    exact (mem_row ht).mp (e.symm ▸ (mem_row ht).mpr hz')
  exact ne (eq_of_subset_of_card_le sub ((mem_level.mp ht).2.le.trans (mem_level.mp hs).2.ge))

/-- A long overlap loses exactly one class from either incident row.
This handles the diagonal correction for a row in a single window. -/
theorem window_degree (hk : 5 ≤ k) (hs : S ∈ level F k) (ht : T ∈ level F k)
    (near : (S ∩ T).card = k - 1) :
    (row F k S ∩ row F k T).card + 1 = (row F k S).card := by
  have size := (mem_level.mp hs).2
  have diff : ∃ z ∈ S, z ∉ T := by
    by_contra! sub
    have le := card_le_card (show S ⊆ S ∩ T from
      fun z hz => mem_inter.mpr ⟨hz,sub z hz⟩)
    omega
  obtain ⟨z,hz,hzt⟩ := diff
  have absent : z ∉ S ∩ T := fun h => hzt (mem_inter.mp h).2
  have eq : insert z (S ∩ T) = S := by
    apply eq_of_subset_of_card_le (insert_subset hz inter_subset_left)
    rw [card_insert_of_notMem absent]
    omega
  have other : column F k z ∉ row F k (S ∩ T) := by
    rw [row_inter hs]
    exact fun h => hzt ((mem_row ht).mp (mem_inter.mp h).2)
  have recover : insert (column F k z) (row F k (S ∩ T)) = row F k S := by
    unfold row
    rw [← image_insert,eq]
  rw [← row_inter hs,← card_insert_of_notMem other,recover]

/-- The only way two successive long overlaps can fail to close a
triangle is at compressed degree three. In particular the center has
zero correction after the two window terms. No transitivity assumption
on long overlaps is used. -/
theorem path_degree (good : Good F) (ns : Unsplit F k) (hk : 5 ≤ k)
    (hs : S ∈ level F k) (ht : T ∈ level F k) (hu : U ∈ level F k)
    (st : (S ∩ T).card = k - 1) (tu : (T ∩ U).card = k - 1)
    (far : (S ∩ U).card ≤ k - 2) :
    (S ∩ U).card = k - 2 ∧ (row F k T).card = 3 ∧
      (row F k S ∩ row F k T).card = 2 ∧ (row F k T ∩ row F k U).card = 2 := by
  have size := (mem_level.mp ht).2
  have ne : S ≠ U := by
    intro eq
    have eqcard := (mem_level.mp hu).2
    rw [eq,inter_self] at far
    omega
  have sub : (S ∩ T) ∪ (T ∩ U) ⊆ T := union_subset inter_subset_right inter_subset_left
  have sub' : (S ∩ T) ∩ (T ∩ U) ⊆ S ∩ U := by
    intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨(mem_inter.mp a).1,(mem_inter.mp b).2⟩
  have bound := card_le_card sub
  have bound' := card_le_card sub'
  have add := card_union_add_card_inter (S ∩ T) (T ∩ U)
  have pos : 0 < ((S ∩ T) ∩ (T ∩ U)).card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨hzST,hzTU⟩ := mem_inter.mp hz
  have large : 2 ≤ (row F k S ∩ row F k T).card := by
    by_contra! small
    have one : (row F k S ∩ row F k T).card ≤ 1 := by omega
    have incl : S ∩ T ⊆ S ∩ U := by
      intro w hw
      have eq : column F k w = column F k z := by
        apply card_le_one.mp one
        · exact mem_inter.mpr ⟨(mem_row hs).mpr (mem_inter.mp hw).1,
            (mem_row ht).mpr (mem_inter.mp hw).2⟩
        · exact mem_inter.mpr ⟨(mem_row hs).mpr (mem_inter.mp hzST).1,
            (mem_row ht).mpr (mem_inter.mp hzST).2⟩
      have hit : column F k w ∈ row F k U := by
        rw [eq]
        exact (mem_row hu).mpr (mem_inter.mp hzTU).2
      exact mem_inter.mpr ⟨(mem_inter.mp hw).1,(mem_row hu).mp hit⟩
    have := card_le_card incl
    omega
  have a := window_degree hk ht hs ((congrArg card (inter_comm T S)).trans st)
  rw [inter_comm (row F k T) (row F k S)] at a
  have b := window_degree hk ht hu tu
  have c := row_inter_one good ns hs hu ne far
  have outer := card_union_add_card_inter (row F k S ∩ row F k T)
    (row F k T ∩ row F k U)
  have h1 := card_le_card (show (row F k S ∩ row F k T) ∪
      (row F k T ∩ row F k U) ⊆ row F k T from
    union_subset inter_subset_right inter_subset_left)
  have h2 : ((row F k S ∩ row F k T) ∩ (row F k T ∩ row F k U)).card ≤ 1 := by
    rw [← c]
    apply card_le_card
    intro a ha
    obtain ⟨l,r⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨(mem_inter.mp l).1,(mem_inter.mp r).2⟩
  omega

end
end Conjectures.Erdos272.Middle.Compressed
