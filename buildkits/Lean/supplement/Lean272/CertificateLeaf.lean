module

public import Lean272.CliqueBranch
public import Lean272.InsertClass
public import Lean272.CoverMultiplicity
public import Lean272.TripleClass
public import Lean272.FractionalCover

/-! A finite certificate format for "Branching and covers" in twentyone.tex.
The checker computes both children from the parent. It does not take candidate
sets, clique bounds, or class-independence proofs from the certificate. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.CertificateLeaf
open Finset

/-! Compute the grid step without choosing a witness to a divisibility
specification. The range is local to the block, including for translated boards. -/

def points (I : Block) : List ℤ :=
  ((List.range ((hi I - lo I).toNat + 1)).map fun (i : ℕ) => lo I + (i : ℤ)).filter
    fun x => decide (x ∈ I)

theorem points_spec (I : Block) : (points I).toFinset = I := by
  ext z
  simp only [points, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · exact fun h => h.2
  intro hz
  have hl := lo_le hz
  have hh := le_hi hz
  have bound : (z - lo I).toNat < (hi I - lo I).toNat + 1 := by omega
  have inside : (z - lo I).toNat ∈ List.range ((hi I - lo I).toNat + 1) :=
    List.mem_range.mpr bound
  exact ⟨⟨(z - lo I).toNat, inside, by omega⟩, hz⟩

def stepGcd (a : ℤ) : List ℤ → ℕ
  | [] => 0
  | x :: xs => Int.gcd (x - a) (stepGcd a xs : ℤ)

theorem stepGcd_spec (a : ℤ) (xs : List ℤ) :
    stepGcd a xs = TripleClass.gap a xs.toFinset := by
  induction xs with
  | nil => simp [stepGcd, TripleClass.gap_empty]
  | cons x xs ih =>
    rw [stepGcd, List.toFinset_cons, TripleClass.gap_insert, ih]

def grid (I : Block) : Block :=
  (Icc (lo I) (hi I)).filter fun x =>
    I.Nonempty ∧ (stepGcd (lo I) (points I) : ℤ) ∣ x - lo I

theorem grid_spec (I : Block) : grid I = TripleClass.hull I := by
  unfold grid TripleClass.hull
  rw [stepGcd_spec, points_spec]

def isProgression (I : Block) : Bool := decide (I.Nonempty ∧ grid I = I)

theorem isProgression_spec (I : Block) : isProgression I = true ↔ AP I := by
  rw [isProgression, decide_eq_true_eq, grid_spec]
  constructor
  · rintro ⟨hn, he⟩
    rw [← he]
    exact TripleClass.hull_ap hn
  intro hp
  exact ⟨hp.ne, Subset.antisymm (TripleClass.hull_forced I I hp Subset.rfl)
    (TripleClass.subset_hull I)⟩

def edge (X Y : Block) : Prop := isProgression (X ∩ Y) = true

instance : DecidableRel edge := fun X Y =>
  inferInstanceAs (Decidable (isProgression (X ∩ Y) = true))

theorem edge_eq : edge = FractionalCover.compatible := by
  funext X Y
  exact propext (isProgression_spec (X ∩ Y))

/-! The two distinct contributions from a class. -/

def legal : Option Block → Bool
  | none => true
  | some I => decide (I.card = 3 ∨ I.card = 4)

def start (V : Family) : Option Block → Family
  | none => ∅
  | some I => V.filter fun Y => I ⊆ Y ∧ ¬ grid I ⊆ Y

theorem start_spec (V : Family) {s : Option Block} (hs : legal s = true) :
    start V s = FractionalCover.initial V s := by
  classical
  cases s with
  | none => rfl
  | some I =>
    rw [legal, decide_eq_true_eq] at hs
    have hn : I.Nonempty := card_pos.mp (by omega)
    ext Y
    rw [start, FractionalCover.initial, mem_filter, mem_filter, grid_spec]
    exact and_congr_right fun _ => TripleClass.implicit_iff_initial hn Y

def survivors (D : Family) (xs : List Block) : Family :=
  D.filter fun X => ∀ Y ∈ xs, ¬ edge Y X

def additions (skip : Family) : List Block → List Block
  | [] => []
  | X :: xs =>
    if X ∉ skip ∧ X ∉ xs ∧ ∀ Y ∈ xs, ¬ edge Y X then X :: additions skip xs
    else additions skip xs

theorem survivors_spec (D : Family) (xs : List Block) :
    survivors D xs = InsertClass.kept FractionalCover.compatible D xs := by
  ext X
  rw [survivors, mem_filter, InsertClass.mem_kept]
  change X ∈ D ∧ (∀ Y ∈ xs, ¬ edge Y X) ↔
    X ∈ D ∧ (∀ Y ∈ xs, ¬ FractionalCover.compatible Y X)
  rw [edge_eq]

theorem additions_spec (skip : Family) (xs : List Block) :
    additions skip xs = InsertClass.emit FractionalCover.compatible skip xs := by
  induction xs with
  | nil => rfl
  | cons X xs ih =>
    have he : (X ∉ skip ∧ X ∉ xs ∧ ∀ Y ∈ xs, ¬ edge Y X) ↔
        X ∉ skip ∧ X ∉ xs ∧ InsertClass.Clear FractionalCover.compatible X xs := by
      unfold InsertClass.Clear
      rw [edge_eq]
    rw [additions, InsertClass.emit]
    by_cases h : X ∉ skip ∧ X ∉ xs ∧ ∀ Y ∈ xs, ¬ edge Y X
    · rw [ite_eq_left h, ite_eq_left (he.mp h), ih]
    rw [ite_eq_right h, ite_eq_right (mt he.mpr h), ih]

def finish (V : Family) (r : FractionalCover.Recipe) : Family :=
  let k := survivors (start V r.seed) r.updates
  k ∪ (additions k r.updates).toFinset

theorem finish_spec (V : Family) (r : FractionalCover.Recipe) (hs : legal r.seed = true) :
    finish V r = r.masks V := by
  classical
  have he : InsertClass.step FractionalCover.compatible = FractionalCover.place := by
    funext D X
    ext Y
    rw [InsertClass.mem_step, FractionalCover.place, mem_insert, mem_filter]
  have hr := (InsertClass.finish FractionalCover.compatible
    (FractionalCover.initial V r.seed) r.updates).2.2
  rw [he] at hr
  dsimp only [finish, FractionalCover.Recipe.masks]
  rw [survivors_spec, start_spec V hs, additions_spec]
  exact hr.symm

/-! Class indices are positions, so duplicated records count separately. -/

structure Cover where
  multiplicity : ℕ
  records : List FractionalCover.Recipe

def Cover.record (c : Cover) (i : ℕ) : FractionalCover.Recipe :=
  (c.records[i]?).getD ⟨none, []⟩

def Cover.indices (c : Cover) : List ℕ := List.range c.records.length

def Cover.column (c : Cover) (V : Family) (i : ℕ) : Family := finish V (c.record i)

def Cover.unsatisfied (c : Cover) (V : Family) : Family :=
  V.filter fun X => CoverMultiplicity.charge c.multiplicity
    (fun i => decide (X ∈ c.column V i)) c.indices ≠ none

def Cover.check (c : Cover) (V : Family) (b : ℕ) : Bool :=
  decide (0 < c.multiplicity ∧ c.multiplicity ≤ 64 ∧
    c.records.length < c.multiplicity * (b + 1) ∧
    (∀ i ∈ c.indices, legal (c.record i).seed = true) ∧ c.unsatisfied V = ∅)

theorem Cover.sound (c : Cover) {V : Family} {b : ℕ} (h : c.check V b = true) :
    CliqueBranch.Upper edge V b := by
  rw [Cover.check, decide_eq_true_eq] at h
  obtain ⟨hm, hmax, hbudget, hlegal, he⟩ := h
  have nd : c.indices.Nodup := List.nodup_range
  have hcover := (CoverMultiplicity.residual_empty_iff hm hmax (c.column V) V
    c.indices nd).mp he
  intro K hsub hK
  refine FractionalCover.indexed_bound (R := edge) hm ?_ hcover ?_ hsub ?_
  · intro i hi
    rw [Cover.column, finish_spec V _ (hlegal i (List.mem_toFinset.mp hi)), edge_eq]
    exact (c.record i).independent V
  · rw [List.toFinset_card_of_nodup nd, Cover.indices, List.length_range]
    exact hbudget
  exact fun _ hx _ hy hne => hK hx hy hne

/-- A sequence of groups is represented by following the residual child.
For individual exceptions use singleton groups in their recorded order. -/
inductive Node where
  | small
  | cover (c : Cover)
  | group (ys : List Block) (miss hit : Node)

def check : Node → Family → ℕ → Bool
  | .small, V, b => decide (V.card ≤ b)
  | .cover c, V, b => c.check V b
  | .group _ _ _, _, 0 => false
  | .group ys miss hit, V, b + 1 =>
    decide (ys.Nodup ∧ ∀ Y ∈ ys, Y ∈ V) &&
      (check miss (CliqueBranch.residual V ys) (b + 1) &&
       check hit (CliqueBranch.pooled edge V ys) b)

theorem sound (t : Node) {V : Family} {b : ℕ} (h : check t V b = true) :
    CliqueBranch.Upper edge V b := by
  induction t generalizing V b with
  | small =>
    rw [check, decide_eq_true_eq] at h
    intro K hsub _
    exact (card_le_card hsub).trans h
  | cover c => exact c.sound h
  | group ys miss hit ihMiss ihHit =>
    cases b with
    | zero => simp [check] at h
    | succ b =>
      rw [check, Bool.and_eq_true, Bool.and_eq_true] at h
      exact CliqueBranch.deletionGroup (ihMiss h.2.1) (ihHit h.2.2)

/-- A checked node supplies the bound on every admissible residual clique. -/
theorem on_candidates (t : Node) {V F : Family} {b : ℕ}
    (h : check t V b = true) (hs : F ⊆ V) (hg : Good F) : F.card ≤ b := by
  have hu := sound t h
  rw [edge_eq] at hu
  exact hu hs hg

/-- The remaining input is acceptance of actual certificate data. This
theorem does not assert existence or successful replay of such data. -/
theorem twentyOne (t : Node) (h : check t (board 21).powerset 216 = true)
    {F : Family} (hin : Inside 21 F) (hg : Good F) : F.card ≤ 216 :=
  on_candidates t h (fun _ hx => mem_powerset.mpr (hin hx)) hg

end Conjectures.Erdos272.Middle.CertificateLeaf
