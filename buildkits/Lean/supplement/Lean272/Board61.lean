module

public import Conjectures.Erdos272.ReduceSecond

/-!
Board 61, second minimum six, first witness alternative.
This is the reduction from the individual inequalities of first-ledger.tex.
It does not assert the outputs of the subdivisions or the grid search.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.Board61
open Finset WorstPoint Holes
open scoped Classical
noncomputable section

variable {F : Family} {c u : ℤ} {B Y : Block} {i o k : ℕ}

/-- Two actual six-members with intermediate overlap, or a shorter member. -/
def First (F : Family) : Prop :=
  (∃ E ∈ F, E.card < 6) ∨
  (∃ E ∈ F.filter (fun X => X.card = 6), ∃ T ∈ F.filter (fun X => X.card = 6),
    E ≠ T ∧ 2 ≤ (E ∩ T).card ∧ (E ∩ T).card ≤ 6 - 2)

/-- The exterior is taken from the union, not the sum of the ordinary lengths. -/
def exterior (F : Family) : ℕ := (board 61 \ region (ordinary F)).card

theorem board_eq (w : Witness F 61 c B) :
    exterior F + (region (ordinary F)).card = 61 ∧
    deficit 61 (ordinary F) + 4 * (ordinary F).card = 3844 := by
  obtain ⟨a, data⟩ := w.main_data (k := 6)
  exact ⟨(card_sdiff_add_card_eq_card data.atlas.sub).trans (card_board 61), data.atlas.eq⟩

/-- The consecutive lower endpoints, including the final exclusive endpoint 62. -/
def sixCut (i : ℕ) : ℕ :=
  if i ≤ 7 then i else if i = 8 then 10 else if i = 9 then 15 else
    if i = 10 then 24 else 62

def northCut (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then 9 else if i = 2 then 12 else
    if i = 3 then 13 else if i = 4 then 16 else if i = 5 then 19 else
    if i = 6 then 24 else if i = 7 then 31 else 62

def SliceAt (cut : ℕ → ℕ) (n i o : ℕ) : Prop :=
  i < n ∧ cut i ≤ o ∧ o < cut (i+1)

private theorem locate (cut : ℕ → ℕ) (z : cut 0 = 0)
    (mono : Monotone cut) (n : ℕ) (ho : o < cut n) :
    ∃! i, SliceAt cut n i o := by
  have existsIndex : ∃ i, SliceAt cut n i o := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases h : o < cut m
      · obtain ⟨j,hj,hl,hu⟩ := ih h
        exact ⟨j, by omega, hl, hu⟩
      exact ⟨m, Nat.lt_succ_self _, by omega, ho⟩
  obtain ⟨j,hj⟩ := existsIndex
  refine ⟨j,hj,?_⟩
  intro l hl
  rcases lt_trichotomy l j with h|h|h
  · exact False.elim (hl.2.2.not_ge ((mono (show l+1 ≤ j by omega)).trans hj.2.1))
  · exact h
  · exact False.elim (hj.2.2.not_ge ((mono (show j+1 ≤ l by omega)).trans hl.2.1))

theorem six_partition (ho : o ≤ 61) : ∃! i, SliceAt sixCut 11 i o := by
  apply locate sixCut rfl
  · intro i j hij
    unfold sixCut
    split_ifs <;> omega
  · exact Nat.lt_succ_of_le ho

private theorem north_tail (hi : 8 ≤ i) : northCut i = 62 := by
  unfold northCut
  split_ifs <;> omega

private theorem north_step (i : ℕ) : northCut i ≤ northCut (i+1) := by
  by_cases hi : 8 ≤ i
  · exact le_of_eq ((north_tail hi).trans (north_tail (show 8 ≤ i+1 by omega)).symm)
  have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    omega
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem north_mono : Monotone northCut := by
  intro i j hij
  induction j with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j+1
    · subst i
      exact le_rfl
    exact le_trans (ih (by omega)) (north_step j)

theorem north_partition (ho : o ≤ 61) : ∃! i, SliceAt northCut 8 i o :=
  locate northCut rfl north_mono 8 (Nat.lt_succ_of_le ho)

/-- A single ordinal for each of the 11+8+8 parts, grouped by first height. -/
def Assigned (h o j : ℕ) : Prop :=
  (h = 6 ∧ SliceAt sixCut 11 j o) ∨
  (h = 7 ∧ 11 ≤ j ∧ SliceAt northCut 8 (j-11) o) ∨
  (h = 8 ∧ 19 ≤ j ∧ SliceAt northCut 8 (j-19) o)

theorem ordinal (w : Witness F 61 c B) (lo : 6 ≤ B.card) (hi : B.card ≤ 8) :
    ∃! j, j < 27 ∧ Assigned B.card (exterior F) j := by
  have he := (board_eq w).1
  have ho : exterior F ≤ 61 := by omega
  by_cases h6 : B.card = 6
  · obtain ⟨j,hj,unique⟩ := six_partition ho
    have hjlt := hj.1
    refine ⟨j,⟨by omega, Or.inl ⟨h6,hj⟩⟩,?_⟩
    rintro l ⟨_,⟨_,hl⟩|⟨h,_,_⟩|⟨h,_,_⟩⟩
    · exact unique l hl
    · omega
    · omega
  obtain ⟨j,hj,unique⟩ := north_partition ho
  have hlt := hj.1
  by_cases h7 : B.card = 7
  · refine ⟨11+j,⟨by omega,Or.inr (Or.inl ⟨h7,by omega,?_⟩)⟩,?_⟩
    · rwa [show 11+j-11 = j by omega]
    rintro l ⟨_,⟨h,_⟩|⟨_,hl,hsl⟩|⟨h,_,_⟩⟩
    · omega
    · have := unique _ hsl
      omega
    · omega
  refine ⟨19+j,⟨by omega,Or.inr (Or.inr ⟨by omega,by omega,?_⟩)⟩,?_⟩
  · rwa [show 19+j-19 = j by omega]
  rintro l ⟨_,⟨h,_⟩|⟨h,_,_⟩|⟨_,hl,hsl⟩⟩
  · omega
  · omega
  · have := unique _ hsl
    omega

def short (F : Family) : Family := F.filter fun S => S.card < 6
def six (F : Family) : Family := F.filter fun S => S.card = 6
def otherRegular (F : Family) (k : ℕ) : Family :=
  (regular F).filter fun S => k ≤ S.card ∧ S ∉ ordinary F
def active (F : Family) (k : ℕ) : Family :=
  F.filter fun S => k ≤ S.card ∧ S ∉ ordinary F

theorem active_card (hk : 3 ≤ k) :
    (active F k).card = (otherRegular F k).card + (mainRows F k).card := by
  have eq : active F k = otherRegular F k ∪ mainRows F k := by
    ext S
    constructor
    · intro hs
      obtain ⟨hS,hkS,ho⟩ := mem_filter.mp hs
      by_cases h : AP S
      · exact mem_union.mpr (.inl (mem_filter.mpr
          ⟨mem_regular.mpr ⟨hS,h,hk.trans hkS⟩,hkS,ho⟩))
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_crooked.mpr ⟨hS,h⟩,hkS⟩))
    intro hs
    rcases mem_union.mp hs with hs|hs
    · obtain ⟨hr,hkS,ho⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨(mem_regular.mp hr).1,hkS,ho⟩
    obtain ⟨hc,hkS⟩ := mem_filter.mp hs
    obtain ⟨hS,h⟩ := mem_crooked.mp hc
    exact mem_filter.mpr ⟨hS,hkS,fun hm =>
      h (mem_regular.mp (mem_byStep.mp hm).1).2.1⟩
  have disj : Disjoint (otherRegular F k) (mainRows F k) := by
    refine disjoint_left.mpr ?_
    intro S hr hc
    exact (mem_crooked.mp (mem_filter.mp hc).1).2
      (mem_regular.mp (mem_filter.mp hr).1).2.1
  rw [eq,card_union_of_disjoint disj]

theorem cover :
    F.card ≤ (ordinary F).card + (short F).card + (active F 6).card := by
  have sub : F ⊆ (ordinary F ∪ short F) ∪ active F 6 := by
    intro S hs
    by_cases ho : S ∈ ordinary F
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl ho)))
    rcases lt_or_ge S.card 6 with h|h
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hs,h⟩))))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hs,h,ho⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))

/-- Support lemma required only for an actual two-anchor subfamily, with
the extra saving when every short member has size five. -/
def Support (F : Family) (c u : ℤ) : Prop :=
  Star (short F) c → Star (short F) u → c ≠ u →
    (short F).card ≤ 61 + 7 ∧
    ((∀ E ∈ short F, E.card = 5) → (short F).card ≤ 61 - 2)

theorem anchors (w : Witness F 61 c B) (r : Second F c u Y)
    (k6 : Y.card = 6) (lo : 6 ≤ B.card) :
    Star (short F) c ∧ Star (short F) u := by
  constructor
  · intro S hs
    obtain ⟨hs,ht⟩ := mem_filter.mp hs
    by_contra h
    have := w.lower S (mem_avoids.mpr ⟨hs,h⟩)
    omega
  intro S hs
  obtain ⟨hs,ht⟩ := mem_filter.mp hs
  by_contra h
  have := r.lower S (mem_avoids.mpr ⟨hs,h⟩)
  omega

def credit (F : Family) : ℕ :=
  if (short F).card = 0 then 78 else
  if ∀ S ∈ short F, S.card = 5 then
    if (short F).card = 1 then 77 else if (short F).card ≤ 6 then 72 else 19
  else 10

theorem short_budget (w : Witness F 61 c B) (r : Second F c u Y)
    (k6 : Y.card = 6) (lo : 6 ≤ B.card) (sp : Support F c u) :
    (short F).card + credit F ≤ 78 := by
  obtain ⟨hc,hu⟩ := anchors w r k6 lo
  obtain ⟨h,h5⟩ := sp hc hu r.diff
  unfold credit
  by_cases hh : ∀ S ∈ short F, S.card = 5
  · have := h5 hh
    rw [ite_eq_left hh]
    split_ifs <;> omega
  rw [ite_eq_right hh]
  split_ifs <;> omega

/-- A local low-target inequality at an arbitrary lower endpoint D₀.
Loss counts unavailable nonordinary regular cells, independently of
the credit for short members. -/
def Bill (F : Family) (k C cap gain : ℕ) : Prop :=
  ∃ D₀ loss : ℕ, D₀ ≤ deficit 61 (ordinary F) ∧
    (otherRegular F k).card + loss ≤ cap ∧
    (mainRows F k).card ≤ (C + D₀) / 4 + gain + loss

theorem bill_total {C cap gain : ℕ} (hk : 3 ≤ k) (b : Bill F k C cap gain) :
    (active F k).card ≤ (C + deficit 61 (ordinary F)) / 4 + gain + cap := by
  obtain ⟨D₀,loss,hd,hr,hg⟩ := b
  rw [active_card hk]
  omega

/-- Reef uses 22. Bloom, Azure and Coral use 21. -/
def sixCap (i : ℕ) : ℕ := if i = 0 ∨ 7 ≤ i then 22 else 21
def nextC (i : ℕ) : ℕ := if i = 0 ∨ 7 ≤ i then 1692 else 1696

theorem raised_units (i : ℕ) :
    nextC i = 4 * (1846 - sixCap i - 440) - 62^2 ∧
    (nextC i - 1296) / 4 = 121 - sixCap i := by
  unfold nextC sixCap
  split_ifs <;> constructor <;> omega

/-- Transfer the joint count back to threshold six without assuming
that missing cells at the two thresholds are independent. -/
theorem raise_to_six (hc : (six F).card ≤ sixCap i)
    (b : Bill F 7 (nextC i) 440 0) :
    (active F 6).card ≤ (1296 + deficit 61 (ordinary F)) / 4 + 78 + 483 := by
  have step : (active F 6).card ≤ (active F 7).card + (six F).card := by
    apply count_union
    intro S hs
    obtain ⟨hs,hk,ho⟩ := mem_filter.mp hs
    rcases lt_or_ge S.card 7 with h|h
    · exact .inr (mem_filter.mpr ⟨hs,by omega⟩)
    exact .inl (mem_filter.mpr ⟨hs,h,ho⟩)
  have h := bill_total (by decide) b
  unfold sixCap at hc
  unfold nextC at h
  split_ifs at * <;> omega

def northC (i : ℕ) : ℕ := if i = 0 then 1296 else 1295

theorem north_units (ho : SliceAt northCut 8 i o) :
    northC i = (if o ≤ 8 then 1296 else 1295) := by
  obtain ⟨hi,hl,hu⟩ := ho
  by_cases h : i = 0
  · subst i
    change o < 9 at hu
    simp [northC, show o ≤ 8 by omega]
  have lower : 9 ≤ northCut i := by
    unfold northCut
    split_ifs <;> omega
  simp [northC,h,show ¬ o ≤ 8 by omega]

theorem szabo61 : szabo 61 = 1846 := by
  simp only [szabo,base,Nat.choose_two_right]

theorem finish (w : Witness F 61 c B)
    (reserve : (short F).card + credit F ≤ 78)
    (price : (active F 6).card ≤
      (1296 + deficit 61 (ordinary F)) / 4 + credit F + 483) :
    F.card ≤ szabo 61 := by
  have hd := (board_eq w).2
  have hf := cover (F := F)
  rw [szabo61]
  omega

/-- A raised comparison is used only when all short members are absent. -/
def SixPart (F : Family) (i : ℕ) : Prop :=
  Bill F 6 1296 483 (credit F) ∨
  ((short F).card = 0 ∧ (six F).card ≤ sixCap i ∧ Bill F 7 (nextC i) 440 0)

theorem partition_bound (w : Witness F 61 c B) (r : Second F c u Y)
    (k6 : Y.card = 6) (lo : 6 ≤ B.card) (hi : B.card ≤ 8)
    (sp : Support F c u) (first : First F)
    (sixRows : First F → B.card = 6 → ∀ i, SliceAt sixCut 11 i (exterior F) → SixPart F i)
    (northRows : First F → 7 ≤ B.card → B.card ≤ 8 →
      ∀ i, SliceAt northCut 8 i (exterior F) → Bill F 6 (northC i) 483 (credit F)) :
    F.card ≤ szabo 61 := by
  apply finish w (short_budget w r k6 lo sp)
  have ho := (board_eq w).1
  by_cases h : B.card = 6
  · obtain ⟨j,hj,_⟩ := six_partition (show exterior F ≤ 61 by omega)
    rcases sixRows first h j hj with b|⟨empty,hc,b⟩
    · exact bill_total (by decide) b
    rw [show credit F = 78 by unfold credit; exact ite_eq_left empty]
    exact raise_to_six hc b
  obtain ⟨j,hj,_⟩ := north_partition (show exterior F ≤ 61 by omega)
  have hb := bill_total (by decide) (northRows first (by omega) hi j hj)
  have hc : northC j ≤ 1296 := by unfold northC; split <;> omega
  omega

def reflected (c : ℤ) : ℕ := min (c-1).toNat (60 - (c-1).toNat)

/-- Input from the grid and shape inequalities at a single pivot. The
grid budget includes both the unrooted and the rooted triple supplies.
The large shape fee is 3168, and R bounds the intermediate rooted shapes. -/
def TenGrid (F : Family) (c : ℤ) (G : ℕ → ℕ → ℕ) (R : ℕ → ℕ) : Prop :=
  ∃ p < 61, 144 * (F.filter (fun S => 6 ≤ S.card)).card ≤
    G (reflected c) p + 3168 + R (reflected c)

def TenTable (G : ℕ → ℕ → ℕ) (R : ℕ → ℕ) : Prop :=
  ∀ d p : ℕ, 2*d ≤ 60 → p < 61 →
    G d p + 3168 + R d + 24509 ≤ 144 * 1847

theorem ten_bound (w : Witness F 61 c B) (r : Second F c u Y)
    (k6 : Y.card = 6) (high : 10 ≤ B.card) (sp : Support F c u)
    {G : ℕ → ℕ → ℕ} {R : ℕ → ℕ}
    (grid : TenGrid F c G R) (table : TenTable G R) :
    F.card ≤ szabo 61 := by
  obtain ⟨hc,hu⟩ := anchors w r k6 (by omega)
  have hs := (sp hc hu r.diff).1
  have bound : (short F).card ≤ 61 + 35 := by omega
  have card : F.card ≤ (short F).card + (F.filter (fun S => 6 ≤ S.card)).card := by
    apply count_union
    intro S hs
    rcases lt_or_ge S.card 6 with h|h
    · exact .inl (mem_filter.mpr ⟨hs,h⟩)
    exact .inr (mem_filter.mpr ⟨hs,h⟩)
  obtain ⟨p,hp,price⟩ := grid
  have room := table (reflected c) p (by unfold reflected; omega) hp
  have margin : 144 * F.card + 10685 ≤ 144 * 1847 := by omega
  rw [szabo61]
  omega

/-- Combine the partitioned comparisons with Strata at nine and the
direct grid at ten. All numeric premises are explicit local inequalities. -/
theorem first_bound (w : Witness F 61 c B) (r : Second F c u Y)
    (k6 : Y.card = 6) (lo : 6 ≤ B.card) (hi : B.card ≤ 10)
    (sp : Support F c u) (first : First F)
    (sixRows : First F → B.card = 6 → ∀ i, SliceAt sixCut 11 i (exterior F) → SixPart F i)
    (northRows : First F → 7 ≤ B.card → B.card ≤ 8 →
      ∀ i, SliceAt northCut 8 i (exterior F) → Bill F 6 (northC i) 483 (credit F))
    (strata : First F → B.card = 9 → Bill F 6 1296 483 (credit F))
    {G : ℕ → ℕ → ℕ} {R : ℕ → ℕ}
    (ten : B.card = 10 → TenGrid F c G R) (table : TenTable G R) :
    F.card ≤ szabo 61 := by
  by_cases h : B.card ≤ 8
  · exact partition_bound w r k6 lo h sp first sixRows northRows
  by_cases high : 10 ≤ B.card
  · exact ten_bound w r k6 high sp (ten (by omega)) table
  exact finish w (short_budget w r k6 lo sp)
    (bill_total (by decide) (strata first (by omega)))

end
end Conjectures.Erdos272.Middle.Board61
