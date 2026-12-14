module

public import Conjectures.Erdos272.ReduceSecond

/-!
The disjoint k = 4 index of four:account. Heights here run all the way to
n - 1, so the preliminary pairs bound is a separate obligation above H_n.
At 150 through 181 the low part is available from two sources. Only one
is needed. No numerical comparison is asserted by the partition.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FourIndex
open Finset WorstPoint
open scoped Classical

variable {n h j : ℕ}

def Domain (n h j : ℕ) : Prop :=
  22 ≤ n ∧ n ≤ 299 ∧ 4 ≤ h ∧ h < n ∧ 1 ≤ j ∧ j ≤ 3

/-- First covered height in the joint uniform and weighted tests on 22–69. -/
def early (n : ℕ) : ℕ :=
  if n ≤ 23 then 7 else if n ≤ 27 then 8 else if n ≤ 33 then 9
  else if n ≤ 40 then 10 else 11

/-- The uniform test has the last two brackets before adding weighted. -/
def uniform (n : ℕ) : ℕ :=
  if n ≤ 51 then early n else if n ≤ 60 then 12 else 13

def Weighted (n h : ℕ) : Prop :=
  (52 ≤ n ∧ n ≤ 69 ∧ h = 11) ∨ (61 ≤ n ∧ n ≤ 69 ∧ h = 12)

/-- The four extra boards at the lower height belong only to case two. -/
def OddTest (n h j : ℕ) : Prop :=
  2 ≤ j ∧
    ((6 ≤ h ∧ (n ≤ 25 ∨ (n = 26 ∧ j = 2))) ∨
     (7 ≤ h ∧ (n ≤ 33 ∨ (n = 34 ∧ j = 2))) ∨
     (8 ≤ h ∧ (n ≤ 42 ∨ (n = 43 ∧ j = 2))) ∨
     (9 ≤ h ∧ (n ≤ 52 ∨ (n = 53 ∧ j = 2))) ∨
     (10 ≤ h ∧ n ≤ 59))

/-- Once the larger-height tests are removed, all indices through 47
use placements or arms. These are the additional entries from 48 on. -/
def Placed (n h j : ℕ) : Prop :=
  n ≤ 47 ∨
  (j = 1 ∧ ((h = 4 ∧ n ≤ 57) ∨ (h = 5 ∧ n ≤ 50) ∨
    (h = 6 ∧ n ≤ 51) ∨ (7 ≤ h ∧ h ≤ 8 ∧ n ≤ 50) ∨
    (h = 9 ∧ n ≤ 51) ∨ (h = 10 ∧ n ≤ 52))) ∨
  (2 ≤ j ∧ h = 4 ∧ (n ≤ 53 ∨ n = 55)) ∨
  (j = 2 ∧ ((h = 5 ∧ n = 49) ∨
    (6 ≤ h ∧ h ≤ 7 ∧ (n = 49 ∨ n = 51)) ∨ (h = 8 ∧ n ≤ 51))) ∨
  (j = 3 ∧ ((h = 7 ∧ (n = 49 ∨ n = 51)) ∨ (h = 8 ∧ n = 49)))

/-- First height of lg:high on boards of size at least 70. -/
def highCut (n : ℕ) : ℕ :=
  if n ≤ 149 then 11 else if n ≤ 209 then 12 else if n ≤ 257 then 13 else 16

theorem early_union (hn : n ≤ 69) :
    early n ≤ h ↔ uniform n ≤ h ∨ Weighted n h := by
  unfold uniform Weighted early
  split_ifs <;> omega

theorem early_small (n : ℕ) : early n ≤ 11 := by
  unfold early
  split_ifs <;> omega

/-- The only weighted keys left after the two earlier providers.
There are eight individual cases on 52–59, three on 60, and 54 on 61–69. -/
theorem weighted_residual (hd : Domain n h j) :
    (n ≤ 69 ∧ h < uniform n ∧ ¬ OddTest n h j ∧ Weighted n h) ↔
      (52 ≤ n ∧ n ≤ 59 ∧ h = 11 ∧ j = 1) ∨ (n = 60 ∧ h = 11) ∨
        (61 ≤ n ∧ n ≤ 69 ∧ (h = 11 ∨ h = 12)) := by
  unfold Domain at hd
  unfold uniform OddTest Weighted
  split
  · omega
  split <;> omega

inductive Route where
  | upper
  | odd
  | weighted
  | placed
  | boxes
  | common
  | short
  | high
  | pairs

/-- Independent conditions for the provider used at a given index. -/
def Region (n h j : ℕ) : Route → Prop
  | .upper => n ≤ 69 ∧ uniform n ≤ h
  | .odd => n ≤ 69 ∧ h < uniform n ∧ OddTest n h j
  | .weighted => n ≤ 69 ∧ h < uniform n ∧ ¬ OddTest n h j ∧ Weighted n h
  | .placed => n ≤ 69 ∧ h < early n ∧ ¬ OddTest n h j ∧ Placed n h j
  | .boxes => n ≤ 69 ∧ h < early n ∧ ¬ OddTest n h j ∧ ¬ Placed n h j
  | .common => 70 ≤ n ∧ n ≤ 181 ∧ h < highCut n
  | .short => 182 ≤ n ∧ h < highCut n
  | .high => 70 ≤ n ∧ highCut n ≤ h ∧ h ≤ n / 2 + 1
  | .pairs => 70 ≤ n ∧ n / 2 + 1 < h

noncomputable def route (n h j : ℕ) : Route :=
  if n ≤ 69 then
    if uniform n ≤ h then .upper
    else if OddTest n h j then .odd
    else if early n ≤ h then .weighted
    else if Placed n h j then .placed else .boxes
  else if n / 2 + 1 < h then .pairs
  else if highCut n ≤ h then .high
  else if n ≤ 181 then .common else .short

theorem high_fits (hn : 70 ≤ n) : highCut n ≤ n / 2 + 1 := by
  unfold highCut
  split_ifs <;> omega

theorem route_sound (n h j : ℕ) : Region n h j (route n h j) := by
  unfold route
  split
  · rename_i hn
    have he := early_union (h := h) hn
    split
    · exact ⟨hn, by assumption⟩
    rename_i hu
    split
    · exact ⟨hn, lt_of_not_ge hu, by assumption⟩
    rename_i ho
    split
    · rename_i ha
      exact ⟨hn, lt_of_not_ge hu, ho, (he.mp ha).resolve_left hu⟩
    rename_i ha
    split <;> exact ⟨hn, lt_of_not_ge ha, ho, by assumption⟩
  · have hn : 70 ≤ n := by omega
    split
    · exact ⟨hn, by assumption⟩
    split
    · exact ⟨hn, by assumption, by omega⟩
    split
    · exact ⟨hn, by assumption, by omega⟩
    exact ⟨by omega, by omega⟩

theorem route_iff (n h j : ℕ) (r : Route) : route n h j = r ↔ Region n h j r := by
  constructor
  · rintro rfl
    exact route_sound n h j
  intro hr
  unfold route
  cases r with
  | upper =>
    obtain ⟨hn, hu⟩ := hr
    rw [ite_eq_left hn, ite_eq_left hu]
  | odd =>
    obtain ⟨hn, hu, ho⟩ := hr
    rw [ite_eq_left hn, ite_eq_right hu.not_ge, ite_eq_left ho]
  | weighted =>
    obtain ⟨hn, hu, ho, hw⟩ := hr
    have he := (early_union (h := h) hn).mpr (Or.inr hw)
    rw [ite_eq_left hn, ite_eq_right hu.not_ge, ite_eq_right ho, ite_eq_left he]
  | placed =>
    obtain ⟨hn, ha, ho, hp⟩ := hr
    have hu : ¬ uniform n ≤ h := fun h' =>
      ha.not_ge ((early_union hn).mpr (Or.inl h'))
    rw [ite_eq_left hn, ite_eq_right hu, ite_eq_right ho, ite_eq_right ha.not_ge, ite_eq_left hp]
  | boxes =>
    obtain ⟨hn, ha, ho, hp⟩ := hr
    have hu : ¬ uniform n ≤ h := fun h' =>
      ha.not_ge ((early_union hn).mpr (Or.inl h'))
    rw [ite_eq_left hn, ite_eq_right hu, ite_eq_right ho, ite_eq_right ha.not_ge, ite_eq_right hp]
  | common =>
    obtain ⟨hn, hn', ht⟩ := hr
    have hc := high_fits hn
    rw [ite_eq_right (show ¬ n ≤ 69 by omega), ite_eq_right (show ¬ n / 2 + 1 < h by omega),
        ite_eq_right ht.not_ge, ite_eq_left hn']
  | short =>
    obtain ⟨hn, ht⟩ := hr
    have hc := high_fits (n := n) (by omega)
    rw [ite_eq_right (show ¬ n ≤ 69 by omega), ite_eq_right (show ¬ n / 2 + 1 < h by omega),
        ite_eq_right ht.not_ge, ite_eq_right (show ¬ n ≤ 181 by omega)]
  | high =>
    obtain ⟨hn, ht, hp⟩ := hr
    rw [ite_eq_right (show ¬ n ≤ 69 by omega), ite_eq_right hp.not_gt, ite_eq_left ht]
  | pairs =>
    obtain ⟨hn, hp⟩ := hr
    rw [ite_eq_right (show ¬ n ≤ 69 by omega), ite_eq_left hp]

theorem partition (n h j : ℕ) : ∃! r, Region n h j r := by
  exact ⟨route n h j, (route_iff n h j _).mp rfl,
    fun r hr => ((route_iff n h j r).mpr hr).symm⟩

/-- The overlap in the upper-board accounting is exactly 32 boards
times eight heights. The common region and the independent direct
high test can be interchanged on precisely this slice. -/
theorem common_overlap (hd : Domain n h j) :
    (Region n h j .common ∧ 150 ≤ n) ↔
      150 ≤ n ∧ n ≤ 181 ∧ 4 ≤ h ∧ h ≤ 11 := by
  unfold Domain at hd
  simp only [Region, highCut]
  split_ifs <;> omega

theorem boxes_range (hr : Region n h j .boxes) :
    48 ≤ n ∧ n ≤ 69 ∧ h ≤ 10 := by
  obtain ⟨hn, hh, _, hp⟩ := hr
  have h48 : ¬ n ≤ 47 := fun h47 => hp (Or.inl h47)
  have he := early_small n
  omega

/-- The three alternatives on a family of second minimum four.
In the odd alternatives nonempty proper intersection leaves sizes 1 or 3. -/
def Overlap (F : Family) (m : ℕ) : Prop :=
  ∃ S ∈ F, ∃ T ∈ F, S.card = 4 ∧ T.card = 4 ∧ S ≠ T ∧ (S ∩ T).card = m

def Pattern (F : Family) (j : ℕ) : Prop :=
  (j = 1 ∧ ((∃ S ∈ F, S.card < 4) ∨ Overlap F 2)) ∨
    ((∀ S ∈ F, 4 ≤ S.card) ∧ ¬ Overlap F 2 ∧
      ((j = 2 ∧ ¬ Overlap F 3) ∨ (j = 3 ∧ Overlap F 3)))

theorem pattern_exists (F : Family) : ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ Pattern F j := by
  by_cases hs : ∃ S ∈ F, S.card < 4
  · exact ⟨1, by decide, by decide, Or.inl ⟨rfl, Or.inl hs⟩⟩
  by_cases hp : Overlap F 2
  · exact ⟨1, by decide, by decide, Or.inl ⟨rfl, Or.inr hp⟩⟩
  have hm : ∀ S ∈ F, 4 ≤ S.card := fun S hS =>
    le_of_not_gt (fun hh => hs ⟨S, hS, hh⟩)
  by_cases ht : Overlap F 3
  · exact ⟨3, by decide, by decide, Or.inr ⟨hm, hp, Or.inr ⟨rfl, ht⟩⟩⟩
  exact ⟨2, by decide, by decide, Or.inr ⟨hm, hp, Or.inl ⟨rfl, ht⟩⟩⟩

variable {F : Family} {S T B Y : Block} {c u : ℤ}

theorem odd_intersections (good : Good F) (hp : Pattern F j) (hj : 2 ≤ j)
    (hs : S ∈ F) (ht : T ∈ F) (hs' : S.card = 4) (ht' : T.card = 4)
    (hne : S ≠ T) :
    (S ∩ T).card = 1 ∨ (j = 3 ∧ (S ∩ T).card = 3) := by
  rcases hp with ⟨hj', _⟩ | ⟨_, hp, ht3⟩
  · omega
  have hlo := card_pos.mpr (good hs ht hne).ne
  have hhi : (S ∩ T).card < 4 := by
    by_contra! hh
    have he : S ∩ T = S :=
      eq_of_subset_of_card_le inter_subset_left (hs'.le.trans hh)
    have hh' : S ⊆ T := by
      rw [← he]
      exact inter_subset_right
    exact hne (eq_of_subset_of_card_le hh' (ht'.le.trans hs'.ge))
  have h2 : (S ∩ T).card ≠ 2 := fun h => hp ⟨S, hs, T, ht, hs', ht', hne, h⟩
  rcases ht3 with ⟨_, no3⟩ | ⟨hj3, _⟩
  · have h3 : (S ∩ T).card ≠ 3 := fun h => no3 ⟨S, hs, T, ht, hs', ht', hne, h⟩
    omega
  omega

/-- The numerical providers are hypotheses at exactly their mathematical
scope. The two overlapping common tests use one premise on 150–181.
No minimum-size choice for measured crooked rows enters the index. -/
theorem bound_of_checks (w : Witness F n c B) (s : Second F c u Y)
    (hn : 22 ≤ n) (hn' : n ≤ 299) (hk : Y.card = 4)
    (pairs : szabo n < F.card → B.card ≤ n / 2 + 1)
    (upper : n ≤ 69 → uniform n ≤ B.card → F.card ≤ szabo n)
    (odd : ∀ j, Domain n B.card j → Pattern F j → OddTest n B.card j → F.card ≤ szabo n)
    (weighted : ∀ j, Domain n B.card j → Pattern F j → Weighted n B.card → F.card ≤ szabo n)
    (placed : ∀ j, Domain n B.card j → Pattern F j →
      Region n B.card j .placed → F.card ≤ szabo n)
    (boxes : ∀ j, Domain n B.card j → Pattern F j → 48 ≤ n → n ≤ 69 → B.card ≤ 10 →
      Region n B.card j .boxes → F.card ≤ szabo n)
    (common : 70 ≤ n → n ≤ 149 → 4 ≤ B.card → B.card ≤ 10 →
      ∀ j, Domain n B.card j → Pattern F j → F.card ≤ szabo n)
    (shared : 150 ≤ n → n ≤ 181 → 4 ≤ B.card → B.card ≤ 11 → F.card ≤ szabo n)
    (short : 182 ≤ n → n ≤ 299 → 4 ≤ B.card → B.card < highCut n → F.card ≤ szabo n)
    (high : 70 ≤ n → n ≤ 299 → highCut n ≤ B.card → B.card ≤ n / 2 + 1 →
      F.card ≤ szabo n) : F.card ≤ szabo n := by
  obtain ⟨D, hD, hu, hle⟩ := w.others u
  have hy := (s.lower D (mem_avoids.mpr ⟨hD, hu⟩)).trans hle
  have lo : 4 ≤ B.card := by omega
  obtain ⟨hB, hc⟩ := mem_avoids.mp w.misses
  have sub : B ⊆ (board n).erase c := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => hc (he ▸ hx), w.inside hB hx⟩
  have limit := card_le_card sub
  rw [card_erase_of_mem w.point, card_board] at limit
  obtain ⟨j, hj, hj', pat⟩ := pattern_exists F
  have hd : Domain n B.card j := ⟨hn, hn', lo, by omega, hj, hj'⟩
  obtain ⟨r, hr, _⟩ := partition n B.card j
  cases r with
  | upper => exact upper hr.1 hr.2
  | odd => exact odd j hd pat hr.2.2
  | weighted => exact weighted j hd pat hr.2.2.2
  | placed => exact placed j hd pat hr
  | boxes =>
    obtain ⟨a, b, e⟩ := boxes_range hr
    exact boxes j hd pat a b e hr
  | common =>
    by_cases hm : 150 ≤ n
    · obtain ⟨a, b, d, e⟩ := (common_overlap hd).mp ⟨hr, hm⟩
      exact shared a b d e
    obtain ⟨a, _, ht⟩ := hr
    have b : n ≤ 149 := by omega
    rw [highCut, ite_eq_left b] at ht
    exact common a b lo (by omega) j hd pat
  | short => exact short hr.1 hn' lo hr.2
  | high => exact high hr.1 hn' hr.2.1 hr.2.2
  | pairs =>
    by_contra! bad
    exact hr.2.not_ge (pairs bad)

end Conjectures.Erdos272.Middle.FourIndex
