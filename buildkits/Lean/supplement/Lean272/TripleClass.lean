module

public import Conjectures.Erdos272.Basic

/-! The implicit classes in the twenty-one point certificate.
The argument works on any finite integer mask. The hull is the filled
grid with step the gcd of all differences from the least point. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleClass
open Finset
open scoped Classical
noncomputable section

variable {I H Y Z : Block} {F E : Family} {a : ℤ} {g : ℕ}

/-- Divisibility specification of the gcd, allowing a zero gcd. -/
def GapSpec (a : ℤ) (I : Block) (g : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ g ↔ ∀ x ∈ I, (d : ℤ) ∣ x - a

theorem GapSpec.insert (h : GapSpec a I g) (x : ℤ) :
    GapSpec a (insert x I) (Int.gcd (x - a) (g : ℤ)) := by
  intro d
  constructor
  · intro hd y hy
    have hc := Int.natCast_dvd_natCast.mpr hd
    rcases mem_insert.mp hy with rfl | hy
    · exact dvd_trans hc (Int.gcd_dvd_left ..)
    have hgd : d ∣ g :=
      Int.natCast_dvd_natCast.mp (dvd_trans hc (Int.gcd_dvd_right ..))
    exact (h d).mp hgd y hy
  · intro k
    have hgd : d ∣ g := (h d).mpr fun y hy => k y (mem_insert.mpr (Or.inr hy))
    exact Int.dvd_gcd (k x (mem_insert_self ..)) (Int.natCast_dvd_natCast.mpr hgd)

theorem gap_exists (a : ℤ) (I : Block) : ∃ g : ℕ, GapSpec a I g := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, fun _ => by simp⟩
  | @insert x I _ ih =>
    obtain ⟨g,h⟩ := ih
    exact ⟨_, h.insert x⟩

def gap (a : ℤ) (I : Block) : ℕ := (gap_exists a I).choose

theorem gap_spec (a : ℤ) (I : Block) : GapSpec a I (gap a I) :=
  (gap_exists a I).choose_spec

theorem GapSpec.eq_gap (h : GapSpec a I g) : g = gap a I :=
  Nat.dvd_antisymm
    ((gap_spec a I g).mpr ((h g).mp (dvd_refl _)))
    ((h _).mpr ((gap_spec a I _).mp (dvd_refl _)))

theorem gap_empty (a : ℤ) : gap a ∅ = 0 := by
  exact (GapSpec.eq_gap (show GapSpec a ∅ 0 from fun _ => by simp)).symm

/-- Iterating this recurrence computes the hull step for triples and four-sets. -/
theorem gap_insert (a x : ℤ) (I : Block) :
    gap a (insert x I) = Int.gcd (x - a) (gap a I : ℤ) :=
  ((gap_spec a I).insert x).eq_gap.symm

def hull (I : Block) : Block :=
  (Icc (lo I) (hi I)).filter fun x =>
    I.Nonempty ∧ (gap (lo I) I : ℤ) ∣ x - lo I

theorem subset_hull (I : Block) : I ⊆ hull I := by
  intro x hx
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo_le hx, le_hi hx⟩, ⟨x,hx⟩,
    (gap_spec (lo I) I _).mp (dvd_refl _) x hx⟩

/-- This is the only hull property needed for the implicit class argument. -/
def Forced (I H : Block) : Prop := ∀ P : Block, AP P → I ⊆ P → H ⊆ P

theorem hull_forced (I : Block) : Forced I (hull I) := by
  intro P hP hIP x hx
  obtain ⟨hb,hn,hg⟩ := mem_filter.mp hx
  obtain ⟨hl,hr⟩ := mem_Icc.mp hb
  have ha := hIP (lo_mem hn)
  have hd : step P ∣ gap (lo I) I :=
    (gap_spec (lo I) I _).mpr fun y hy => hP.line.divides ha (hIP hy)
  exact hP.line.fills ha (hIP (hi_mem hn)) hl hr
    (dvd_trans (Int.natCast_dvd_natCast.mpr hd) hg)

theorem gap_pos (hc : 2 ≤ I.card) : 0 < gap (lo I) I := by
  have hn : I.Nonempty := card_pos.mp (by omega)
  have hd := (gap_spec (lo I) I _).mp (dvd_refl _) _ (hi_mem hn)
  have hlt := card_ge_two.mp hc
  by_contra! h
  have he : gap (lo I) I = 0 := by omega
  obtain ⟨k,hk⟩ := hd
  rw [he, Nat.cast_zero, zero_mul] at hk
  omega

theorem hull_line (hc : 2 ≤ I.card) : Line (hull I) (gap (lo I) I) := by
  have hn : I.Nonempty := card_pos.mp (by omega)
  refine ⟨gap_pos hc, ⟨lo I, subset_hull I (lo_mem hn)⟩, ?_, ?_⟩
  · intro x y hx hy
    have hd := dvd_sub (mem_filter.mp hy).2.2 (mem_filter.mp hx).2.2
    rwa [show y - lo I - (x - lo I) = y - x by ring] at hd
  · intro x y z hx hy hxz hzy hd
    have hl := (mem_Icc.mp (mem_filter.mp hx).1).1
    have hr := (mem_Icc.mp (mem_filter.mp hy).1).2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.trans hxz, hzy.trans hr⟩, hn, ?_⟩
    rw [show z - lo I = z - x + (x - lo I) by ring]
    exact dvd_add hd (mem_filter.mp hx).2.2

theorem hull_ap (hn : I.Nonempty) : AP (hull I) := by
  by_cases hc : 2 ≤ I.card
  · exact (hull_line hc).ap
  have hs := small_ap hn (by omega)
  have he : hull I = I :=
    Subset.antisymm (hull_forced I I hs Subset.rfl) (subset_hull I)
  rw [he]
  exact hs

/-- Thus the gcd formula agrees exactly with intersection of all
progressions containing the mask, as required by the certificate. -/
theorem mem_hull_iff (hn : I.Nonempty) (x : ℤ) :
    x ∈ hull I ↔ ∀ P : Block, AP P → I ⊆ P → x ∈ P :=
  ⟨fun hx P hp hi => hull_forced I P hp hi hx,
    fun h => h (hull I) (hull_ap hn) (subset_hull I)⟩

/-- Restricting the intersection to progressions on the board makes no
difference, since the hull itself lies on that board. -/
theorem mem_hull_iff_board (hn : I.Nonempty) {B : Block} (hb : AP B)
    (hi : I ⊆ B) (x : ℤ) :
    x ∈ hull I ↔ ∀ P : Block, P ⊆ B → AP P → I ⊆ P → x ∈ P :=
  ⟨fun hx P _ hp hs => hull_forced I P hp hs hx,
    fun h => h (hull I) (hull_forced I B hb hi) (hull_ap hn) (subset_hull I)⟩

def ImplicitRow (I H Y : Block) : Prop := I ⊆ Y ∧ ¬ H ⊆ Y

/-- Translate the gcd test into the missing-point form of the initial class. -/
theorem implicit_iff_initial (hn : I.Nonempty) (Y : Block) :
    ImplicitRow I (hull I) Y ↔ I ⊆ Y ∧
      ∃ z : ℤ, z ∉ Y ∧ ∀ P : Block, AP P → I ⊆ P → z ∈ P := by
  constructor
  · intro hy
    refine ⟨hy.1, ?_⟩
    by_contra h
    apply hy.2
    intro z hz
    by_contra hm
    exact h ⟨z, hm, (mem_hull_iff hn z).mp hz⟩
  · rintro ⟨hi,z,hm,hz⟩
    exact ⟨hi, fun hs => hm (hs ((mem_hull_iff hn z).mpr hz))⟩

theorem incompatible (hf : Forced I H) (hy : ImplicitRow I H Y) (hz : I ⊆ Z) :
    ¬ AP (Y ∩ Z) := by
  intro ha
  have hi : I ⊆ Y ∩ Z := fun _ hx => mem_inter.mpr ⟨hy.1 hx,hz hx⟩
  exact hy.2 fun _ hx => (mem_inter.mp (hf _ ha hi hx)).1

/-- Any forced mask suffices, even if it is smaller than the hull. -/
theorem implicit_bound (hF : Good F) (hf : Forced I H) :
    (F.filter (ImplicitRow I H)).card ≤ 1 := by
  apply card_le_one.mpr
  intro Y hY Z hZ
  obtain ⟨hy,hi⟩ := mem_filter.mp hY
  obtain ⟨hz,hj⟩ := mem_filter.mp hZ
  by_contra hne
  exact incompatible hf hi hj.1 (hF hy hz hne)

theorem hull_class_bound (hF : Good F) (I : Block) :
    (F.filter (ImplicitRow I (hull I))).card ≤ 1 :=
  implicit_bound hF (hull_forced I)

/-- The two submask indicators used at the exceptional orbit. -/
theorem submask_charge (I Y : Block) :
    (if I ⊆ Y then 1 else 0) - (if hull I ⊆ Y then 1 else 0) =
      (if ImplicitRow I (hull I) Y then 1 else 0 : ℕ) := by
  by_cases h : hull I ⊆ Y
  · have hi := (subset_hull I).trans h
    simp [ImplicitRow, h, hi]
  · simp [ImplicitRow, h]

/-- Additional explicit masks containing the hull are automatically
incompatible with all implicit masks. Only explicit pairs need checking. -/
theorem mixed_class_independent (V : Family) (I : Block)
    (hexp : ∀ Y ∈ E, hull I ⊆ Y)
    (hcheck : ∀ Y ∈ E, ∀ Z ∈ E, Y ≠ Z → ¬ AP (Y ∩ Z)) :
    ∀ Y ∈ V.filter (fun X => ImplicitRow I (hull I) X ∨ X ∈ E),
    ∀ Z ∈ V.filter (fun X => ImplicitRow I (hull I) X ∨ X ∈ E),
      Y ≠ Z → ¬ AP (Y ∩ Z) := by
  intro Y hY Z hZ hne
  have hi := (mem_filter.mp hY).2
  have hj := (mem_filter.mp hZ).2
  rcases hi with hi | hi
  · have hx : I ⊆ Z := hj.elim (fun h => h.1)
      (fun h => (subset_hull I).trans (hexp Z h))
    exact incompatible (hull_forced I) hi hx
  rcases hj with hj | hj
  · rw [inter_comm]
    exact incompatible (hull_forced I) hj ((subset_hull I).trans (hexp Y hi))
  exact hcheck Y hi Z hj hne

theorem mixed_class_bound (hF : Good F) (I : Block)
    (hexp : ∀ Y ∈ E, hull I ⊆ Y)
    (hcheck : ∀ Y ∈ E, ∀ Z ∈ E, Y ≠ Z → ¬ AP (Y ∩ Z)) :
    (F.filter fun Y => ImplicitRow I (hull I) Y ∨ Y ∈ E).card ≤ 1 := by
  apply card_le_one.mpr
  intro Y hY Z hZ
  by_contra hne
  exact mixed_class_independent F I hexp hcheck Y hY Z hZ hne
    (hF (mem_filter.mp hY).1 (mem_filter.mp hZ).1 hne)

end
end Conjectures.Erdos272.Middle.TripleClass
