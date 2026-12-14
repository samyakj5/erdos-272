module

public import Conjectures.Erdos272.Basic

/-! The joint nonordinary step deficit (low80.tex, lg:low-loss).
Grid intervals are encoded by extension lengths beyond the common block.
A nearest-hit class is indexed directly by the absent corner (x-1,y-1). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LowLoss
open Finset
open scoped Classical BigOperators
noncomputable section

abbrev Cell := ℕ × ℕ

def diag (p : Cell) := p.1 + p.2

/-- Number of entries on diagonals strictly below d. -/
def triangle (d : ℕ) := (d+1).choose 2

theorem triangle_succ (d : ℕ) :
    triangle (d+1) = triangle d + (d+1) := by
  have h := Nat.choose_succ_succ (d+1) 1
  rw [Nat.choose_one_right] at h
  rw [Nat.add_comm (triangle d)]
  exact h

theorem triangle_mono {a b : ℕ} (h : a ≤ b) : triangle a ≤ triangle b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  induction c with
  | zero => exact le_rfl
  | succ c ih =>
    rw [Nat.add_succ, triangle_succ]
    omega

theorem card_triangle (C : Finset Cell) (r : ℕ)
    (h : ∀ p ∈ C, diag p < r) : C.card ≤ triangle r := by
  have he : C.card = ∑ d ∈ range r, (C.filter (fun p => diag p = d)).card := by
    apply card_eq_sum_card_fiberwise (f := diag)
    exact fun p hp => mem_range.mpr (h p hp)
  have hs : (∑ d ∈ range r, (d+1)) = triangle r := by
    clear h he
    induction r with
    | zero => rw [sum_range_zero]; rfl
    | succ r ih => rw [sum_range_succ, ih, triangle_succ]
  rw [he, ← hs]
  apply sum_le_sum
  intro d _
  refine le_trans ?_ (card_range (d+1)).le
  apply card_le_card_of_injOn (fun p : Cell => p.1)
  · intro p hp
    have hd := (mem_filter.mp hp).2
    apply mem_range.mpr
    change p.1 < d+1
    unfold diag at hd
    omega
  · intro p hp q hq heq
    have hd := (mem_filter.mp hp).2
    have hf := (mem_filter.mp hq).2
    change p.1 = q.1 at heq
    unfold diag at hd hf
    exact Prod.ext heq (by omega)

/-- Layer count for the first m terms of q, q-1, q-1, q-2, q-2, q-2, ...
with truncation at zero. Each diagonal d has d+1 slots. -/
def prefixCost (q m : ℕ) : ℕ :=
  ∑ d ∈ range q, min m (triangle (d+1))

theorem prefixCost_step (q m d : ℕ)
    (hlo : triangle d ≤ m) (hhi : m < triangle (d+1)) :
    prefixCost q (m+1) = prefixCost q m + (q-d) := by
  induction q with
  | zero => simp [prefixCost]
  | succ q ih =>
    unfold prefixCost at ih ⊢
    rw [sum_range_succ, sum_range_succ, ih]
    rcases lt_or_ge q d with h|h
    · have := triangle_mono (a := q+1) (b := d) (by omega)
      omega
    · have := triangle_mono (a := d+1) (b := q+1) (by omega)
      omega

/-- On the paper's tested range no term used by the prefix search is
negative, even before adding the nonnegative fixed-pair excess. -/
theorem prefix_nonnegative {n j m d : ℕ}
    (hn : 60 ≤ n) (hj : j ≤ 6) (hm : m < 2*n) (hd : triangle d ≤ m) :
    j + 2 + d ≤ n := by
  have aux (a : ℕ) : 4*a ≤ triangle a + 6 := by
    induction a with
    | zero => omega
    | succ a ih =>
      rw [triangle_succ]
      by_cases ha : a < 3
      · interval_cases a <;> decide
      omega
  have := aux d
  omega

theorem sum_le_prefix (C : Finset Cell) (q : ℕ) :
    (∑ p ∈ C, (q - diag p)) ≤ prefixCost q C.card := by
  induction q with
  | zero => simp [prefixCost]
  | succ q ih =>
    let D := C.filter (fun p => diag p < q+1)
    have hb : D.card ≤ min C.card (triangle (q+1)) :=
      le_min (card_le_card (filter_subset ..))
        (card_triangle D (q+1) (fun _ hp => (mem_filter.mp hp).2))
    have he : (∑ p ∈ C, (q+1 - diag p)) =
        (∑ p ∈ C, (q - diag p)) + D.card := by
      calc
        _ = ∑ p ∈ C, ((q - diag p) + if diag p < q+1 then 1 else 0) := by
          apply sum_congr rfl
          intro p _
          split <;> omega
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [he, prefixCost, sum_range_succ]
    exact Nat.add_le_add ih hb

/-- The first strictly successful prefix, including the empty prefix.
If no prefix of length at most 2n succeeds the answer is 2n+1. -/
def firstPrefix (n q H : ℕ) (τ : ℤ) : ℕ :=
  Nat.find (show ∃ m : ℕ, m = 2*n+1 ∨ τ < ((H + prefixCost q m : ℕ) : ℤ)
    from ⟨2*n+1, Or.inl rfl⟩)

theorem firstPrefix_le (n q H m : ℕ) (τ : ℤ)
    (h : τ < ((H + prefixCost q m : ℕ) : ℤ)) : firstPrefix n q H τ ≤ m := by
  unfold firstPrefix
  exact Nat.find_min' _ (Or.inr h)

/-- Number of starts of length i compatible with j specified consecutive
terms in a grid of at most g positions. -/
def slots (g j i : ℕ) := min (i+1-j) (g+1-i)

def fitted (u j v ℓ : ℕ) (p : Cell) : Prop :=
  p.1 ≤ u ∧ p.2 ≤ v ∧ ℓ ≤ j + diag p

def allowance (g ℓ : ℕ) := ∑ i ∈ Icc ℓ g, slots g 1 i

def erosion (g ℓ j : ℕ) := ∑ i ∈ Icc ℓ g, (slots g 1 i - slots g j i)

theorem erosion_add {g ℓ j : ℕ} (hj : 1 ≤ j) :
    erosion g ℓ j + (∑ i ∈ Icc ℓ g, slots g j i) = allowance g ℓ := by
  unfold erosion allowance
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold slots
  omega

theorem fitted_card {u j v g ℓ : ℕ} (hg : u+j+v ≤ g) (C : Finset Cell)
    (hf : ∀ p ∈ C, fitted u j v ℓ p) :
    C.card ≤ ∑ i ∈ Icc ℓ g, slots g j i := by
  have he : C.card =
      ∑ i ∈ Icc ℓ g, (C.filter (fun p => j + diag p = i)).card := by
    apply card_eq_sum_card_fiberwise (f := fun p => j + diag p)
    intro p hp
    obtain ⟨hu,hv,hl⟩ := hf p hp
    exact mem_Icc.mpr ⟨hl, by change j + (p.1 + p.2) ≤ g; omega⟩
  rw [he]
  apply sum_le_sum
  intro i _
  apply le_min
  · refine le_trans ?_ (card_range (i+1-j)).le
    apply card_le_card_of_injOn (fun p : Cell => p.1)
    · intro p hp
      have hd := (mem_filter.mp hp).2
      unfold diag at hd
      apply mem_range.mpr
      change p.1 < i+1-j
      omega
    · intro p hp q hq heq
      have hd := (mem_filter.mp hp).2
      have he' := (mem_filter.mp hq).2
      unfold diag at hd he'
      change p.1 = q.1 at heq
      exact Prod.ext heq (by omega)
  · refine le_trans ?_ (card_range (g+1-i)).le
    apply card_le_card_of_injOn (fun p : Cell => u - p.1)
    · intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      obtain ⟨hu,hv,_⟩ := hf p hp
      unfold diag at hd
      apply mem_range.mpr
      change u - p.1 < g+1-i
      omega
    · intro p hp q hq heq
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      obtain ⟨hq,he'⟩ := mem_filter.mp hq
      have hu := (hf p hp).1
      have hv := (hf q hq).1
      unfold diag at hd he'
      change u - p.1 = u - q.1 at heq
      exact Prod.ext (by omega) (by omega)

/-- Grid indexed from zero, with common block [u,u+j). -/
def covers (u j : ℕ) (p : Cell) (z : ℕ) : Prop :=
  u ≤ z + p.1 ∧ z < u+j+p.2

def misses (u j : ℕ) (X : Finset ℕ) : Prop :=
  ∀ z ∈ X, z < u ∨ u+j ≤ z

def mark (u j : ℕ) (X : Finset ℕ) : Cell :=
  let L := X.filter (fun z => z < u)
  let R := X.filter (fun z => u+j ≤ z)
  (u - ((if h : L.Nonempty then L.max' h else 0) + 1),
    (if h : R.Nonempty then R.min' h else 0) - (u+j))

/-- An occupied class really has two hits, and its entire corner interval
is empty in the row. The hits and the empty segment are the data needed
to apply a fixed-pair estimate with exclusions. -/
structure Nearest (u j v : ℕ) (X : Finset ℕ) (p : Cell) : Prop where
  left : p.1 < u
  right : p.2 < v
  leftHit : u - (p.1+1) ∈ X
  rightHit : u+j+p.2 ∈ X
  empty : ∀ z ∈ X, ¬ covers u j p z

/-- The extremal regular intervals start and end at the common block.
Each measured row meets every actual regular interval. -/
structure Step (u j v ℓ : ℕ) (A : Finset Cell) : Prop where
  fit : ∀ p ∈ A, fitted u j v ℓ p
  begins : ∃ p ∈ A, p.1 = 0
  ends : ∃ p ∈ A, p.2 = 0

def meets (u j : ℕ) (A : Finset Cell) (X : Finset ℕ) : Prop :=
  ∀ p ∈ A, ∃ z ∈ X, covers u j p z

theorem mark_nearest {u j v ℓ : ℕ} {A : Finset Cell} {X : Finset ℕ}
    (ha : Step u j v ℓ A) (hh : meets u j A X) (hm : misses u j X) :
    Nearest u j v X (mark u j X) := by
  obtain ⟨p,hp,hp0⟩ := ha.begins
  obtain ⟨q,hq,hq0⟩ := ha.ends
  obtain ⟨y,hy,hy₁,hy₂⟩ := hh p hp
  obtain ⟨x,hx,hx₁,hx₂⟩ := hh q hq
  let L := X.filter (fun z => z < u)
  let R := X.filter (fun z => u+j ≤ z)
  have hL : L.Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx, by have := hm x hx; omega⟩⟩
  have hyR : y ∈ R := mem_filter.mpr ⟨hy,by have := hm y hy; omega⟩
  have hR : R.Nonempty := ⟨y,hyR⟩
  have hleft : L.max' hL ∈ X ∧ L.max' hL < u :=
    mem_filter.mp (max'_mem L hL)
  have hright : R.min' hR ∈ X ∧ u+j ≤ R.min' hR :=
    mem_filter.mp (min'_mem R hR)
  have hmin : R.min' hR ≤ y := min'_le _ _ hyR
  have hfit := (ha.fit p hp).2.1
  have hm' : mark u j X = (u - (L.max' hL+1), R.min' hR - (u+j)) := by
    unfold mark
    dsimp only
    rw [dite_eq_left hL, dite_eq_left hR]
  rw [hm']
  constructor
  · change u - (L.max' hL+1) < u
    omega
  · change R.min' hR - (u+j) < v
    omega
  · change u - (u - (L.max' hL+1)+1) ∈ X
    rw [show u - (u - (L.max' hL+1)+1) = L.max' hL by omega]
    exact hleft.1
  · change u+j+(R.min' hR - (u+j)) ∈ X
    rw [show u+j+(R.min' hR - (u+j)) = R.min' hR by omega]
    exact hright.1
  · intro z hz hcov
    change u ≤ z + (u - (L.max' hL+1)) ∧ z < u+j+(R.min' hR - (u+j)) at hcov
    rcases hm z hz with hl|hr
    · have : z ≤ L.max' hL := le_max' L z (mem_filter.mpr ⟨hz,hl⟩)
      omega
    · have : R.min' hR ≤ z := min'_le R z (mem_filter.mpr ⟨hz,hr⟩)
      omega

/-- Every corner above the short diagonal creates a distinct missing
interval in addition to the erosion already forced by the block. -/
theorem corner_loss {u j v g ℓ : ℕ} {A D : Finset Cell}
    (hj : 1 ≤ j) (hg : u+j+v ≤ g) (ha : Step u j v ℓ A)
    (hd : ∀ p ∈ D, p.1 < u ∧ p.2 < v ∧ p ∉ A) :
    erosion g ℓ j + (D.card - triangle (ℓ-j)) ≤ allowance g ℓ - A.card := by
  let E := D.filter (fun p => ¬ diag p < ℓ-j)
  have hc := card_triangle (D.filter (fun p => diag p < ℓ-j)) (ℓ-j)
    (fun _ hp => (mem_filter.mp hp).2)
  have he : (D.filter (fun p => diag p < ℓ-j)).card + E.card = D.card :=
    card_filter_add_card_filter_not (s := D) (fun p => diag p < ℓ-j)
  have hdis : Disjoint A E := by
    apply disjoint_left.mpr
    intro p hp hpe
    exact (hd p (mem_filter.mp hpe).1).2.2 hp
  have ht : ∀ p ∈ A ∪ E, fitted u j v ℓ p := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact ha.fit p h
    obtain ⟨hp',hl⟩ := mem_filter.mp h
    obtain ⟨hu,hv,_⟩ := hd p hp'
    exact ⟨hu.le,hv.le,by omega⟩
  have hf := fitted_card hg _ ht
  rw [card_union_of_disjoint hdis] at hf
  have hb := erosion_add (g := g) (ℓ := ℓ) hj
  omega

variable {α : Type*}

/-- Upper bound over *distinct* occupied classes, allowing many members
to have identical grid traces. -/
theorem total_le_prefix (M : Finset α) (f : α → Cell) (w : α → ℕ) (q : ℕ)
    (hp : ∀ p ∈ M.image f, (∑ x ∈ M.filter (fun x => f x = p), w x) ≤ q - diag p) :
    (∑ x ∈ M, w x) ≤ prefixCost q (M.image f).card := by
  calc
    _ = ∑ p ∈ M.image f, ∑ x ∈ M.filter (fun x => f x = p), w x := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      have he : (M.image f).filter (fun p => f x = p) = {f x} := by
        ext p
        rw [mem_filter, mem_singleton]
        constructor
        · exact fun h => h.2.symm
        · rintro rfl
          exact ⟨mem_image_of_mem f hx, rfl⟩
      rw [← sum_filter, he, sum_singleton]
    _ ≤ ∑ p ∈ M.image f, (q - diag p) := sum_le_sum hp
    _ ≤ _ := sum_le_prefix _ _

/-- Missing-block rows and their occupied nearest-hit classes. -/
def off (M : Finset α) (X : α → Finset ℕ) (u j : ℕ) :=
  M.filter (fun x => misses u j (X x))

def marks (M : Finset α) (X : α → Finset ℕ) (u j : ℕ) :=
  (off M X u j).image (fun x => mark u j (X x))

/-- Joint loss at a fixed nonordinary step. The input tariffs are exactly
the common-block cost H and the per-pair bound with excess J, one of
each per tested threshold. Neither occupancy nor a loss estimate is assumed.
The gap in grid units is j+1+diag p, hence j+diag p forbidden positions. -/
theorem low_loss {u j v g ℓ n : ℕ} {A : Finset Cell}
    (hj : 1 ≤ j) (hg : u+j+v ≤ g) (ha : Step u j v ℓ A)
    (M : Finset α) (X : α → Finset ℕ) (hh : ∀ x ∈ M, meets u j A (X x))
    (tests : Finset ℕ) (w : ℕ → α → ℕ) (H J : ℕ → ℕ) (τ : ℕ → ℤ)
    (hex : ∀ t ∈ tests, τ t < ((∑ x ∈ M, w t x : ℕ) : ℤ))
    (hcommon : ∀ t ∈ tests,
      (∑ x ∈ M.filter (fun x => ¬ misses u j (X x)), w t x) ≤ H t)
    (hpair : ∀ t ∈ tests, ∀ p ∈ marks M X u j,
      (∑ x ∈ (off M X u j).filter (fun x => mark u j (X x) = p), w t x) ≤
        n + J t - (j+2) - diag p) :
    erosion g ℓ j +
      ((tests.sup (fun t => firstPrefix n (n + J t - (j+2)) (H t) (τ t))) -
        (ℓ-j+1).choose 2) ≤ allowance g ℓ - A.card := by
  have hmark : ∀ p ∈ marks M X u j, p.1 < u ∧ p.2 < v ∧ p ∉ A := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hmiss⟩ := mem_filter.mp hx
    have hv := mark_nearest ha (hh x hx) hmiss
    refine ⟨hv.left,hv.right,?_⟩
    intro hmem
    obtain ⟨z,hz,hcov⟩ := hh x hx _ hmem
    exact hv.empty z hz hcov
  have hcount :
      tests.sup (fun t => firstPrefix n (n + J t - (j+2)) (H t) (τ t)) ≤
        (marks M X u j).card := by
    apply Finset.sup_le
    intro t ht
    apply firstPrefix_le
    have ht₁ := hex t ht
    have ht₂ := hcommon t ht
    have ht₃ : (∑ x ∈ off M X u j, w t x) ≤
        prefixCost (n + J t - (j+2)) (marks M X u j).card :=
      total_le_prefix (off M X u j) (fun x => mark u j (X x)) (w t)
        (n + J t - (j+2)) (hpair t ht)
    have he : (∑ x ∈ off M X u j, w t x) +
        (∑ x ∈ M.filter (fun x => ¬ misses u j (X x)), w t x) = ∑ x ∈ M, w t x :=
      sum_filter_add_sum_filter_not M (fun x => misses u j (X x)) (w t)
    omega
  have hc := corner_loss hj hg ha hmark
  unfold triangle at hc
  omega

end
end Conjectures.Erdos272.Middle.LowLoss
