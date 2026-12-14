module

public import Conjectures.Erdos272.Basic

/-! The residual cover argument in twentyone.tex, "Branching and covers". -/

@[expose] public section
namespace Conjectures.Erdos272.Middle.FractionalCover
open Finset
noncomputable section
open scoped BigOperators Classical

section Counting

variable {α ι : Type*} {R : α → α → Prop} {K V : Finset α}
variable {J : Finset ι} {C : ι → Finset α} {cost : ι → ℕ} {m b : ℕ}

def IsClique (R : α → α → Prop) (K : Finset α) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → R x y

def IsClass (R : α → α → Prop) (D : Finset α) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ¬ R x y

variable [DecidableEq α]

/-- Count by vertex first and by class second. Different indices may give
identical classes, and an integer cost can encode several copies at once. -/
theorem weighted_incidence
    (hclass : ∀ i ∈ J, IsClass R (C i))
    (hcover : ∀ x ∈ V, m ≤ ∑ i ∈ J, if x ∈ C i then cost i else 0)
    (hsub : K ⊆ V) (hK : IsClique R K) :
    m * K.card ≤ ∑ i ∈ J, cost i := by
  calc
    m * K.card = ∑ _x ∈ K, m := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ x ∈ K, ∑ i ∈ J, if x ∈ C i then cost i else 0 :=
      sum_le_sum fun x hx => hcover x (hsub hx)
    _ = ∑ i ∈ J, ∑ x ∈ K, if x ∈ C i then cost i else 0 := sum_comm
    _ ≤ ∑ i ∈ J, cost i := by
      apply sum_le_sum
      intro i hi
      have hone : (K.filter fun x => x ∈ C i).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨hxK, hxC⟩ := mem_filter.mp hx
        obtain ⟨hyK, hyC⟩ := mem_filter.mp hy
        by_contra hne
        exact hclass i hi x hxC y hyC hne (hK x hxK y hyK hne)
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right (cost i) hone).trans_eq (one_mul _)

/-- The exact floor bound for a positive cover multiplicity. -/
theorem weighted_floor (hm : 0 < m)
    (hclass : ∀ i ∈ J, IsClass R (C i))
    (hcover : ∀ x ∈ V, m ≤ ∑ i ∈ J, if x ∈ C i then cost i else 0)
    (hsub : K ⊆ V) (hK : IsClique R K) :
    K.card ≤ (∑ i ∈ J, cost i) / m := by
  apply (Nat.le_div_iff_mul_le hm).mpr
  rw [Nat.mul_comm]
  exact weighted_incidence hclass hcover hsub hK

theorem weighted_bound (hm : 0 < m)
    (hclass : ∀ i ∈ J, IsClass R (C i))
    (hcover : ∀ x ∈ V, m ≤ ∑ i ∈ J, if x ∈ C i then cost i else 0)
    (hbudget : (∑ i ∈ J, cost i) < m * (b + 1))
    (hsub : K ⊆ V) (hK : IsClique R K) :
    K.card ≤ b := by
  rw [Nat.mul_comm m (b + 1)] at hbudget
  exact (weighted_floor hm hclass hcover hsub hK).trans
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr hbudget))

/-- The verifier's uncompressed test. A candidate occurs at most once per
index. There is no requirement that the map from indices to classes be injective. -/
theorem indexed_bound (hm : 0 < m)
    (hclass : ∀ i ∈ J, IsClass R (C i))
    (hcover : ∀ x ∈ V, m ≤ (J.filter fun i => x ∈ C i).card)
    (hbudget : J.card < m * (b + 1))
    (hsub : K ⊆ V) (hK : IsClique R K) :
    K.card ≤ b := by
  refine weighted_bound (cost := fun _ => 1) hm hclass ?_ ?_ hsub hK
  · intro x hx
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact hcover x hx
  rw [sum_const, smul_eq_mul, mul_one]
  exact hbudget

end Counting

/-- Compatibility is only queried for distinct masks in the graph. -/
def compatible (X Y : Block) : Prop := AP (X ∩ Y)

/-- A witness outside X in every progression containing I is precisely a
missing point of the progression hull. No gcd implementation is assumed. -/
def initial (V : Family) : Option Block → Family
  | none => ∅
  | some I => V.filter fun X => I ⊆ X ∧
      ∃ z : ℤ, z ∉ X ∧ ∀ P : Block, AP P → I ⊆ P → z ∈ P

theorem initial_class (V : Family) (seed : Option Block) :
    IsClass compatible (initial V seed) := by
  cases seed with
  | none => simp [initial, IsClass]
  | some I =>
    intro X hX Y hY _ hXY
    simp only [initial, mem_filter] at hX hY
    obtain ⟨_, hIX, z, hz, hforce⟩ := hX
    have hI : I ⊆ X ∩ Y := fun _ hi => mem_inter.mpr ⟨hIX hi, hY.2.1 hi⟩
    exact hz (mem_inter.mp (hforce _ hXY hI)).1

/-- Remove neighbours before inserting a mask, even on repeated insertions. -/
def place (D : Family) (X : Block) : Family :=
  insert X (D.filter fun Y => ¬ compatible X Y)

theorem place_class {D : Family} (hD : IsClass compatible D) (X : Block) :
    IsClass compatible (place D X) := by
  intro Y hY Z hZ hne hYZ
  simp only [place, mem_insert, mem_filter] at hY hZ
  rcases hY with rfl | ⟨hy, hy'⟩
  · rcases hZ with rfl | ⟨_, hz'⟩
    · exact hne rfl
    exact hz' hYZ
  rcases hZ with rfl | ⟨hz, _⟩
  · apply hy'
    unfold compatible at hYZ ⊢
    rw [inter_comm]
    exact hYZ
  exact hD _ hy _ hz hne hYZ

theorem insertions_class (updates : List Block) {D : Family}
    (hD : IsClass compatible D) :
    IsClass compatible (updates.foldl place D) := by
  induction updates generalizing D with
  | nil => exact hD
  | cons X xs ih => exact ih (place_class hD X)

structure Recipe where
  seed : Option Block
  updates : List Block

def Recipe.masks (r : Recipe) (V : Family) : Family :=
  r.updates.foldl place (initial V r.seed)

theorem Recipe.independent (r : Recipe) (V : Family) :
    IsClass compatible (r.masks V) :=
  insertions_class r.updates (initial_class V r.seed)

/-- Apply a sequence of w class records to a residual node. The pointwise
coverage and strict budget are certificate obligations. The class property
follows from the construction, and K is any admissible residual subfamily. -/
theorem residual_bound {V K : Family} {w m b : ℕ} (r : ℕ → Recipe)
    (hm : 0 < m)
    (hcover : ∀ X ∈ V, m ≤ ((range w).filter fun i => X ∈ (r i).masks V).card)
    (hbudget : w < m * (b + 1)) (hsub : K ⊆ V) (hK : Good K) :
    K.card ≤ b := by
  apply indexed_bound (R := compatible) (C := fun i => (r i).masks V)
    (J := range w) hm (fun i _ => (r i).independent V) hcover
    (by rw [card_range]; exact hbudget) hsub
  exact fun _ hx _ hy hne => hK hx hy hne

end
end Conjectures.Erdos272.Middle.FractionalCover
