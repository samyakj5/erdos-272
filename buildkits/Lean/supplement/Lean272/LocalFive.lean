module

public import Lean272.WitnessSplit

/-!
Five-member reduction for the local ledger on boards 25 through 59.
An unsplit pair of intermediate overlap at minimum five forces height five.
The estimates for the individual ranges are separate hypotheses.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LocalFive
open Finset WorstPoint WitnessSplit
open scoped Classical

def Smaller (F : Family) : Prop := ∃ X ∈ F, X.card < 5

/-- The split in upper5 requires a third member cutting the intersection. -/
def ProperSplit (F : Family) : Prop :=
  ∃ U ∈ level F 5, ∃ V ∈ level F 5, U ≠ V ∧
    2 ≤ (U ∩ V).card ∧ (U ∩ V).card ≤ 3 ∧
    ∃ T ∈ level F 5, 0 < (U ∩ V ∩ T).card ∧ (U ∩ V ∩ T).card < (U ∩ V).card

def MinimumFive (F : Family) : Prop := (level F 5).Nonempty ∧ NoShort F 5

def Through (F : Family) (c : ℤ) (H : ℕ) : Prop :=
  ∀ X ∈ F, X.card < H → c ∈ X

def CommonPair (F : Family) (c d : ℤ) : Prop :=
  c ≠ d ∧ ∀ X ∈ F, X.card < 5 → c ∈ X ∧ d ∈ X

variable {n : ℕ} {F : Family} {c d : ℤ} {B Y : Block}

theorem through (w : Witness F n c B) {H : ℕ} (le : H ≤ B.card) :
    Through F c H := by
  intro X hx hsmall
  by_contra hc
  exact hsmall.not_ge (le.trans (w.lower X (mem_avoids.mpr ⟨hx, hc⟩)))

theorem common_pair (w : Witness F n c B) (r : Second F c d Y)
    (hk : Y.card = 5) : CommonPair F c d := by
  refine ⟨r.diff, ?_⟩
  intro X hx hsmall
  exact short_points w r hx (by omega)

theorem minimum_five (r : Second F c d Y) (hk : Y.card = 5)
    (hs : ¬ Smaller F) : MinimumFive F := by
  refine ⟨⟨Y, mem_level.mpr ⟨(mem_avoids.mp r.misses).1, hk⟩⟩, ?_⟩
  intro X hx
  exact le_of_not_gt fun h => hs ⟨X, hx, h⟩

/-- A point of the intersection off c has an avoider of size at most five.
It has size exactly five by the minimum assumption and still contains c. -/
theorem forced_split (w : Witness F n c B) (r : Second F c d Y)
    (hk : Y.card = 5) (high : 5 < B.card) (floor : NoShort F 5)
    (mid : Intermediate F 5) : ProperSplit F := by
  obtain ⟨U, hu, V, hv, ne, lo, hi⟩ := mid
  have off : ∃ x ∈ U ∩ V, x ≠ c := by
    by_contra hn
    have sub : U ∩ V ⊆ ({c} : Block) := by
      intro x hx
      by_cases he : x = c
      · exact mem_singleton.mpr he
      exact False.elim (hn ⟨x, hx, he⟩)
    have hcard := card_le_card sub
    rw [card_singleton] at hcard
    omega
  obtain ⟨x, hx, hxc⟩ := off
  obtain ⟨T, ht, hxt, hle⟩ := r.rest x hxc
  have ht5 : T ∈ level F 5 :=
    mem_level.mpr ⟨ht, le_antisymm (hle.trans hk.le) (floor T ht)⟩
  refine ⟨U, hu, V, hv, ne, lo, hi, T, ht5, card_pos.mpr ⟨c, ?_⟩, ?_⟩
  · exact mem_inter.mpr ⟨mem_inter.mpr ⟨level_through w high hu,
      level_through w high hv⟩, level_through w high ht5⟩
  · by_contra! hge
    have he : U ∩ V ∩ T = U ∩ V := eq_of_subset_of_card_le inter_subset_left hge
    have hmem : x ∈ U ∩ V ∩ T := by rw [he]; exact hx
    exact hxt (mem_inter.mp hmem).2

theorem twin_height (w : Witness F n c B) (r : Second F c d Y)
    (hk : Y.card = 5) (floor : NoShort F 5) (ns : ¬ ProperSplit F)
    (mid : Intermediate F 5) : B.card = 5 := by
  have lo := second_le w r
  have upper : ¬ 5 < B.card := fun large => ns (forced_split w r hk large floor mid)
  omega

inductive Provider where
  | portico | reed | willow | lower | right | small | twin
  | sweep | plain | supplement | penthouse | left

/-- Ranges within 25 ≤ n ≤ 59 and 5 ≤ h ≤ 10. Portico takes precedence,
then Reed. On 40 and 42 the supplementary input covers all three heights.
Left and right are Calculations A and B, respectively, of upper5. -/
def Band (n h : ℕ) : Provider → Prop
  | .portico => (n ≤ 33 ∧ 7 ≤ h) ∨ (n ≤ 42 ∧ 8 ≤ h) ∨ (n ≤ 52 ∧ 9 ≤ h) ∨ 10 ≤ h
  | .reed => n ≤ 30 ∧ h = 6
  | .willow => n ≤ 49 ∧ h = 5
  | .lower => (31 ≤ n ∧ n ≤ 33 ∧ h = 6) ∨
      (34 ≤ n ∧ n ≤ 42 ∧ 6 ≤ h ∧ h ≤ 7) ∨ (43 ≤ n ∧ n ≤ 49 ∧ 6 ≤ h ∧ h ≤ 8)
  | .right => (50 ≤ n ∧ n ≤ 52 ∧ h ≤ 8) ∨ (53 ≤ n ∧ h ≤ 9)
  | .small => (n ≤ 30 ∧ h = 5) ∨ (31 ≤ n ∧ n ≤ 33 ∧ h ≤ 6) ∨
      (34 ≤ n ∧ n ≤ 35 ∧ h ≤ 7)
  | .twin => 36 ≤ n ∧ n ≤ 49 ∧ h = 5
  | .sweep => n = 36 ∧ h ≤ 7
  | .plain => (37 ≤ n ∧ n ≤ 39 ∧ h ≤ 6) ∨
      (40 ≤ n ∧ n ≤ 49 ∧ n ≠ 40 ∧ n ≠ 42 ∧ h ≤ 7)
  | .supplement => (n = 40 ∨ n = 42) ∧ h ≤ 7
  | .penthouse => (37 ≤ n ∧ n ≤ 39 ∧ h = 7) ∨
      (43 ≤ n ∧ n ≤ 49 ∧ h = 8) ∨ (53 ≤ n ∧ h = 9)
  | .left => 50 ≤ n ∧ h ≤ 8

/-- NoSplit is the one-or-four condition. Absence of a proper split alone
allows intermediate overlaps, as needed by the small sweep and Calculation A. -/
def Geometry (F : Family) : Provider → Prop
  | .portico | .reed => True
  | .willow | .lower | .right => Smaller F ∨ ProperSplit F
  | .small | .left => MinimumFive F ∧ ¬ ProperSplit F
  | .twin => MinimumFive F ∧ ¬ ProperSplit F ∧ Intermediate F 5
  | .sweep | .plain | .supplement | .penthouse => MinimumFive F ∧ NoSplit F 5

def Assigned (n k h : ℕ) (F : Family) (p : Provider) : Prop :=
  25 ≤ n ∧ n ≤ 59 ∧ k = 5 ∧ k ≤ h ∧ h ≤ 10 ∧ Band n h p ∧ Geometry F p

private theorem exists_band (w : Witness F n c B) (r : Second F c d Y)
    (hk : Y.card = 5) : ∃ p, Band n B.card p ∧ Geometry F p := by
  have lo : 5 ≤ B.card := hk.ge.trans (second_le w r)
  by_cases hp : Band n B.card .portico
  · exact ⟨.portico, hp, trivial⟩
  by_cases hr : Band n B.card .reed
  · exact ⟨.reed, hr, trivial⟩
  simp only [Band] at hp hr
  by_cases firstCase : Smaller F ∨ ProperSplit F
  · by_cases highBoard : 50 ≤ n
    · exact ⟨.right, by simp only [Band]; omega, firstCase⟩
    by_cases lowHeight : B.card = 5
    · exact ⟨.willow, ⟨by omega, lowHeight⟩, firstCase⟩
    exact ⟨.lower, by simp only [Band]; omega, firstCase⟩
  have hm := minimum_five r hk (fun small => firstCase (.inl small))
  have ns : ¬ ProperSplit F := fun split => firstCase (.inr split)
  by_cases smallBoard : n ≤ 35
  · exact ⟨.small, by simp only [Band]; omega, hm, ns⟩
  by_cases upper : 50 ≤ n ∧ B.card ≤ 8
  · exact ⟨.left, upper, hm, ns⟩
  by_cases mid : Intermediate F 5
  · have ht := twin_height w r hk hm.2 ns mid
    exact ⟨.twin, ⟨by omega, by omega, ht⟩, hm, ns, mid⟩
  have extreme := no_split w.good mid
  by_cases sweep : n = 36
  · exact ⟨.sweep, ⟨sweep, by omega⟩, hm, extreme⟩
  by_cases extra : n = 40 ∨ n = 42
  · exact ⟨.supplement, ⟨extra, by omega⟩, hm, extreme⟩
  by_cases pent : Band n B.card .penthouse
  · exact ⟨.penthouse, pent, hm, extreme⟩
  simp only [Band] at pent
  exact ⟨.plain, by simp only [Band]; omega, hm, extreme⟩

/-- Coverage uses no numerical evidence or assumed order of the two witnesses. -/
theorem coverage (nl : 25 ≤ n) (nu : n ≤ 59) (w : Witness F n c B)
    (r : Second F c d Y) (hk : Y.card = 5) (hi : B.card ≤ 10) :
    ∃ p, Assigned n Y.card B.card F p := by
  obtain ⟨p, hb, hg⟩ := exists_band w r hk
  exact ⟨p, nl, nu, hk, second_le w r, hi, hb, hg⟩

/-- Each field is an outstanding bound for the given family. The two
threshold estimates take containment at the indicated threshold, which
can be strictly below the observed height. -/
structure Estimates (n h : ℕ) (F : Family) (c d : ℤ) : Prop where
  portico : ∀ H : ℕ, ((H = 7 ∧ n ≤ 33) ∨ (H = 8 ∧ n ≤ 42) ∨
    (H = 9 ∧ n ≤ 52) ∨ (H = 10 ∧ n ≤ 59)) →
    CommonPair F c d → Through F c H → F.card ≤ szabo n
  reed : Band n h .reed → CommonPair F c d → Through F c 6 → F.card ≤ szabo n
  willow : Band n h .willow → CommonPair F c d →
    Smaller F ∨ ProperSplit F → F.card ≤ szabo n
  lower : Band n h .lower → CommonPair F c d → Through F c h →
    Smaller F ∨ ProperSplit F → F.card ≤ szabo n
  right : Band n h .right → CommonPair F c d → Through F c h →
    Smaller F ∨ ProperSplit F → F.card ≤ szabo n
  small : Band n h .small → MinimumFive F → ¬ ProperSplit F → F.card ≤ szabo n
  twin : Band n h .twin → MinimumFive F → ¬ ProperSplit F →
    Intermediate F 5 → F.card ≤ szabo n
  sweep : Band n h .sweep → MinimumFive F → NoSplit F 5 → F.card ≤ szabo n
  plain : Band n h .plain → MinimumFive F → NoSplit F 5 → F.card ≤ szabo n
  supplement : Band n h .supplement → MinimumFive F → NoSplit F 5 → F.card ≤ szabo n
  penthouse : ∀ H : ℕ, ((H = 7 ∧ n ≤ 39) ∨ (H = 8 ∧ n ≤ 49) ∨ (H = 9 ∧ n ≤ 59)) →
    MinimumFive F → NoSplit F 5 → Through F c H → F.card ≤ szabo n
  left : Band n h .left → MinimumFive F → ¬ ProperSplit F → F.card ≤ szabo n

/-- Conditional local family bound of ledger5, with Reed supplying the
height-six cases at 25–30 and Portico taking every larger height there. -/
theorem bound (nl : 25 ≤ n) (nu : n ≤ 59) (w : Witness F n c B)
    (r : Second F c d Y) (hk : Y.card = 5) (hi : B.card ≤ 10)
    (est : Estimates n B.card F c d) : F.card ≤ szabo n := by
  have cp := common_pair w r hk
  obtain ⟨p, _, _, _, _, _, hb, hg⟩ := coverage nl nu w r hk hi
  cases p with
  | portico =>
    rcases hb with ⟨top, h⟩ | ⟨top, h⟩ | ⟨top, h⟩ | h
    · exact est.portico 7 (.inl ⟨rfl, top⟩) cp (through w h)
    · exact est.portico 8 (.inr (.inl ⟨rfl, top⟩)) cp (through w h)
    · exact est.portico 9 (.inr (.inr (.inl ⟨rfl, top⟩))) cp (through w h)
    exact est.portico 10 (.inr (.inr (.inr ⟨rfl, nu⟩))) cp (through w h)
  | reed => exact est.reed hb cp (through w hb.2.ge)
  | willow => exact est.willow hb cp hg
  | lower => exact est.lower hb cp (through w le_rfl) hg
  | right => exact est.right hb cp (through w le_rfl) hg
  | small => exact est.small hb hg.1 hg.2
  | twin => exact est.twin hb hg.1 hg.2.1 hg.2.2
  | sweep => exact est.sweep hb hg.1 hg.2
  | plain => exact est.plain hb hg.1 hg.2
  | supplement => exact est.supplement hb hg.1 hg.2
  | penthouse =>
    rcases hb with ⟨_, top, h⟩ | ⟨_, top, h⟩ | ⟨_, h⟩
    · exact est.penthouse 7 (.inl ⟨rfl, top⟩) hg.1 hg.2 (through w h.ge)
    · exact est.penthouse 8 (.inr (.inl ⟨rfl, top⟩)) hg.1 hg.2 (through w h.ge)
    exact est.penthouse 9 (.inr (.inr ⟨rfl, nu⟩)) hg.1 hg.2 (through w h.ge)
  | left => exact est.left hb hg.1 hg.2

end Conjectures.Erdos272.Middle.LocalFive
