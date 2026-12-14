module

public import Conjectures.Erdos272.ReduceSecond

/-!
Local coverage for second avoidance minimum six, on boards 22 through 59.
The partition is unconditional. The final reduction separates the arithmetic
and incidence estimates still needed for the family bound.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LocalSix
open WorstPoint

/-- The last two providers use the same pivot ledger with different thresholds. -/
inductive Provider where
  | portico | reed | short6 | reserve | rank | ledger6 | pier6 | pier7

/-- The Boolean is true for a smaller member or a proper split as defined
in ledger6. A split of a five-point intersection alone does not set it.
Portico has priority over all the narrower ranges. The common-pair argument
takes (34,7) before the reserve, and the reserve includes its three endpoints.
The unsplit rank comparison takes precedence over Pier through board 53. -/
def Band (n h : ℕ) (first : Bool) : Provider → Prop
  | .portico => n ≤ 24 ∨ (n ≤ 33 ∧ 7 ≤ h) ∨ (n ≤ 42 ∧ 8 ≤ h) ∨
      (n ≤ 52 ∧ 9 ≤ h) ∨ 10 ≤ h
  | .reed => 25 ≤ n ∧ n ≤ 30 ∧ h = 6
  | .short6 => (31 ≤ n ∧ n ≤ 34 ∧ h = 6) ∨ (n = 34 ∧ h = 7)
  | .reserve => (35 ≤ n ∧ n ≤ 37 ∧ h = 7) ∨
      (43 ≤ n ∧ n ≤ 48 ∧ h = 8) ∨ (53 ≤ n ∧ h = 9)
  | .rank => first = false ∧ n ≤ 53 ∧
      ((35 ≤ n ∧ h = 6) ∨ (38 ≤ n ∧ h = 7) ∨ (49 ≤ n ∧ h = 8))
  | .ledger6 => first = true ∧ 35 ≤ n ∧ n ≤ 53 ∧ h = 6
  | .pier6 => first = true ∧
      ((54 ≤ n ∧ h = 6) ∨ (38 ≤ n ∧ h = 7) ∨ (49 ≤ n ∧ h = 8))
  | .pier7 => first = false ∧ 54 ≤ n ∧ 6 ≤ h ∧ h ≤ 8

/-- Include the full domain so that no assignment covers another minimum. -/
def Assigned (n k h : ℕ) (first : Bool) (r : Provider) : Prop :=
  22 ≤ n ∧ n ≤ 59 ∧ k = 6 ∧ k ≤ h ∧ h ≤ 10 ∧ Band n h first r

private theorem exists_band {n h : ℕ} (lo : 6 ≤ h) (hi : h ≤ 10) (first : Bool) :
    ∃ r, Band n h first r := by
  by_cases hp : Band n h first .portico
  · exact ⟨.portico, hp⟩
  by_cases hr : Band n h first .reed
  · exact ⟨.reed, hr⟩
  by_cases hs : Band n h first .short6
  · exact ⟨.short6, hs⟩
  by_cases hv : Band n h first .reserve
  · exact ⟨.reserve, hv⟩
  simp only [Band] at hp hr hs hv
  cases first with
  | false =>
    by_cases hn : n ≤ 53
    · exact ⟨.rank, rfl, hn, by omega⟩
    exact ⟨.pier7, rfl, by omega, lo, by omega⟩
  | true =>
    by_cases he : n ≤ 53 ∧ h = 6
    · exact ⟨.ledger6, rfl, by omega, he⟩
    exact ⟨.pier6, rfl, by omega⟩

theorem disjoint {n k h : ℕ} {first : Bool} {r s : Provider}
    (hr : Assigned n k h first r) (hs : Assigned n k h first s) : r = s := by
  have a := hr.2.2.2.2.2
  have b := hs.2.2.2.2.2
  cases r <;> cases s <;> first
    | rfl
    | (simp only [Band] at a b; omega)
    | (cases first <;> simp [Band] at a b)

/-- Exact disjoint cover of the local k = 6 slice in coverage.tex. -/
theorem partition {n k h : ℕ} (nl : 22 ≤ n) (nu : n ≤ 59) (hk : k = 6)
    (lo : k ≤ h) (hi : h ≤ 10) (first : Bool) :
    ∃! r, Assigned n k h first r := by
  obtain ⟨r, hr⟩ := exists_band (show 6 ≤ h by omega) hi first
  have ar : Assigned n k h first r := ⟨nl, nu, hk, lo, hi, hr⟩
  exact ⟨r, ar, fun _ hs => disjoint hs ar⟩

def Smaller (F : Family) : Prop := ∃ X ∈ F, X.card < 6

def ProperSplit (F : Family) : Prop :=
  ∃ U ∈ F, ∃ V ∈ F, ∃ Y ∈ F,
    U.card = 6 ∧ V.card = 6 ∧ Y.card = 6 ∧ U ≠ V ∧
    2 ≤ (U ∩ V).card ∧ (U ∩ V).card ≤ 4 ∧
    0 < (U ∩ V ∩ Y).card ∧ (U ∩ V ∩ Y).card < (U ∩ V).card

def MinimumSix (F : Family) : Prop :=
  (∃ Y ∈ F, Y.card = 6) ∧ ∀ X ∈ F, 6 ≤ X.card

def CommonPair (F : Family) (c d : ℤ) : Prop :=
  c ≠ d ∧ ∀ X ∈ F, X.card < 6 → c ∈ X ∧ d ∈ X

/-- Only the minimum-six split indices 62–64 are omitted at these three
Pier inputs. A shorter member at the same input still needs the pivot test. -/
def Omission (n h : ℕ) : Prop :=
  ((n = 38 ∨ n = 39) ∧ h = 7) ∨ (n = 49 ∧ h = 8)

variable {n : ℕ} {F : Family} {c d : ℤ} {B Y : Block}

theorem common_pair (w : Witness F n c B) (r : Second F c d Y)
    (hk : Y.card = 6) (lo : Y.card ≤ B.card) : CommonPair F c d := by
  refine ⟨r.diff, ?_⟩
  intro X hx small
  constructor
  · by_contra miss
    have lower := w.lower X (mem_avoids.mpr ⟨hx, miss⟩)
    omega
  · by_contra miss
    have lower := r.lower X (mem_avoids.mpr ⟨hx, miss⟩)
    omega

theorem minimum_six (r : Second F c d Y) (hk : Y.card = 6)
    (hs : ¬ Smaller F) : MinimumSix F := by
  refine ⟨⟨Y, (mem_avoids.mp r.misses).1, hk⟩, ?_⟩
  intro X hx
  exact Nat.le_of_not_gt (fun h => hs ⟨X, hx, h⟩)

/-- Interfaces to the paper's local upper bounds for a fixed witnessed family.
Each branch states the actual geometry or incidence hypothesis that must be
proved sufficient. In particular the rank estimate needs no height-six premise. -/
structure Estimates (n h : ℕ) (F : Family) (c d : ℤ) : Prop where
  portico : Band n h false .portico → F.card ≤ szabo n
  reed : Band n h false .reed → F.card ≤ szabo n
  short6 : Band n h false .short6 → CommonPair F c d → F.card ≤ szabo n
  reserve : Band n h false .reserve → CommonPair F c d → F.card ≤ szabo n
  rank : 35 ≤ n → n ≤ 53 → MinimumSix F → ¬ ProperSplit F → F.card ≤ szabo n
  ledger6 : Band n h true .ledger6 → CommonPair F c d →
    Smaller F ∨ ProperSplit F → F.card ≤ szabo n
  pier6 : Band n h true .pier6 → CommonPair F c d →
    Smaller F ∨ (MinimumSix F ∧ ProperSplit F ∧ ¬ Omission n h) → F.card ≤ szabo n
  penthouse : Omission n h → MinimumSix F → F.card ≤ szabo n
  pier7 : Band n h false .pier7 → MinimumSix F → ¬ ProperSplit F → F.card ≤ szabo n

/-- A witnessed k = 6 bound, conditional only on the separate estimates above.
The minimum-six case is recovered from the second witness, rather than postulated.
At an omitted input Penthouse is used only when there is no shorter member. -/
theorem bound (nl : 22 ≤ n) (nu : n ≤ 59) (w : Witness F n c B)
    (r : Second F c d Y) (hk : Y.card = 6) (lo : Y.card ≤ B.card)
    (hi : B.card ≤ 10) (est : Estimates n B.card F c d) : F.card ≤ szabo n := by
  have cp := common_pair w r hk lo
  have flag : ∃ b : Bool, b = true ↔ Smaller F ∨ ProperSplit F := by
    by_cases hb : Smaller F ∨ ProperSplit F
    · exact ⟨true, iff_of_true rfl hb⟩
    exact ⟨false, iff_of_false Bool.false_ne_true hb⟩
  obtain ⟨b, hb⟩ := flag
  obtain ⟨provider, ha, _⟩ := partition nl nu hk lo hi b
  have branch := ha.2.2.2.2.2
  have other (hf : b = false) : MinimumSix F ∧ ¬ ProperSplit F := by
    have hn (hx : Smaller F ∨ ProperSplit F) : False :=
      Bool.false_ne_true (hf.symm.trans (hb.mpr hx))
    exact ⟨minimum_six r hk (fun hs => hn (.inl hs)), fun hs => hn (.inr hs)⟩
  cases provider with
  | portico => exact est.portico branch
  | reed => exact est.reed branch
  | short6 => exact est.short6 branch cp
  | reserve => exact est.reserve branch cp
  | rank =>
    obtain ⟨hf, top, range⟩ := branch
    obtain ⟨hm, hns⟩ := other hf
    exact est.rank (by omega) top hm hns
  | ledger6 =>
    have ht : b = true := branch.1
    exact est.ledger6 (ht ▸ branch) cp (hb.mp ht)
  | pier6 =>
    have ht : b = true := branch.1
    have applyPier := est.pier6 (ht ▸ branch) cp
    rcases hb.mp ht with hs | hs
    · exact applyPier (.inl hs)
    by_cases small : Smaller F
    · exact applyPier (.inl small)
    have hm := minimum_six r hk small
    by_cases ho : Omission n B.card
    · exact est.penthouse ho hm
    exact applyPier (.inr ⟨hm, hs, ho⟩)
  | pier7 =>
    have hf : b = false := branch.1
    exact est.pier7 (hf ▸ branch) (other hf).1 (other hf).2

end Conjectures.Erdos272.Middle.LocalSix
