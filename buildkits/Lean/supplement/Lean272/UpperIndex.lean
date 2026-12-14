module

public import Conjectures.Erdos272.ReduceSecond

/-!
The upper-board partition in Sections lg:high, lg:second and sec:coverage-map.
The direct size-four, window and scalar calculations take precedence over
overlapping geometric records. This file proves the partition and a transfer
rule. It does not assert the numerical estimates of the individual providers.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UpperIndex

/-- After the preliminary pairs bound. The first minimum is h, the second k. -/
def Domain (n k h : ℕ) : Prop :=
  150 ≤ n ∧ n ≤ 299 ∧ 4 ≤ k ∧ k ≤ h ∧ h ≤ 1 + n / 2

/-- The largest height left by lg:high. -/
def ceiling (n : ℕ) : ℕ :=
  if n ≤ 209 then 11 else if n ≤ 257 then 12 else 15

inductive Provider where
  | high
  | fourhigh
  | short
  | window
  | scalar
  | block11
  | eleven
  | twelve
  | threshold15
  | early
  | late
  deriving DecidableEq

/-- Disjoint portions of the paper's tests, relative to Domain.
The two exceptional slices at height eleven are removed before early runs.
The k=h=12 and k=h=15 slices have their own proofs. -/
def Region (n k h : ℕ) : Provider → Prop
  | .high => ceiling n < h
  | .fourhigh => n ≤ 181 ∧ k = 4 ∧ h ≤ 11
  | .short => 182 ≤ n ∧ k = 4 ∧ h ≤ ceiling n
  | .window => n ≤ 199 ∧ 5 ≤ k ∧ k ≤ 6 ∧ h ≤ 11
  | .scalar => 200 ≤ n ∧ 5 ≤ k ∧ k ≤ 6 ∧ h ≤ ceiling n
  | .block11 => n ≤ 168 ∧ 8 ≤ k ∧ h = 11
  | .eleven => 169 ≤ n ∧ n ≤ 186 ∧ k = 11 ∧ h = 11
  | .twelve => 210 ≤ n ∧ n ≤ 257 ∧ k = 12 ∧ h = 12
  | .threshold15 => 258 ≤ n ∧ k = 15 ∧ h = 15
  | .early => n ≤ 257 ∧ 7 ≤ k ∧ k ≤ 11 ∧ h ≤ ceiling n ∧
      ¬ (n ≤ 168 ∧ 8 ≤ k ∧ h = 11) ∧
      ¬ (169 ≤ n ∧ n ≤ 186 ∧ k = 11 ∧ h = 11)
  | .late => 258 ≤ n ∧ 7 ≤ k ∧ k ≤ 14 ∧ h ≤ 15

/-- A deterministic assignment with direct checks before geometric ones. -/
def provider (n k h : ℕ) : Provider :=
  if ceiling n < h then .high
  else if k = 4 then
    if n ≤ 181 then .fourhigh else .short
  else if k ≤ 6 then
    if n ≤ 199 then .window else .scalar
  else if n ≤ 257 then
    if n ≤ 168 ∧ 8 ≤ k ∧ h = 11 then .block11
    else if 169 ≤ n ∧ n ≤ 186 ∧ k = 11 ∧ h = 11 then .eleven
    else if k = 12 then .twelve else .early
  else if k = 15 then .threshold15 else .late

variable {n k h j b : ℕ}

private theorem provider_if (p : Prop) [Decidable p] (x y z : Provider) :
    (if p then x else y) = z ↔ (p ∧ x = z) ∨ (¬p ∧ y = z) := by
  by_cases hp : p <;> simp [hp]

/-- The assignment agrees in both directions with the independent ranges. -/
theorem provider_iff (hd : Domain n k h) (r : Provider) :
    provider n k h = r ↔ Region n k h r := by
  unfold Domain at hd
  have a : n ≤ 209 → ceiling n = 11 := fun h₁ => ite_eq_left h₁
  have c : 210 ≤ n → n ≤ 257 → ceiling n = 12 := by
    intro h₁ h₂
    simp [ceiling, show ¬ n ≤ 209 by omega, h₂]
  have d : 258 ≤ n → ceiling n = 15 := by
    intro h₁
    simp [ceiling, show ¬ n ≤ 209 by omega, show ¬ n ≤ 257 by omega]
  cases r <;> simp [provider, provider_if, Region] <;> omega

/-- Code zero denotes a direct proof for all three alternatives. In the
late geometric schedule code two denotes their two terminal alternatives. -/
def code : Provider → ℕ → ℕ
  | .early, a => a
  | .late, a => min a 2
  | _, _ => 0

theorem late_code (hj : 1 ≤ j) (hj' : j ≤ 3) :
    code .late j = b ↔
      (b = 1 ∧ j = 1) ∨ (b = 2 ∧ (j = 2 ∨ j = 3)) := by
  change min j 2 = b ↔ _
  omega

/-- An independent description of which branch a record proves. -/
def Assigned (n k h j : ℕ) (key : Provider × ℕ) : Prop :=
  Region n k h key.1 ∧
    match key.1 with
    | .early => key.2 = j
    | .late => (key.2 = 1 ∧ j = 1) ∨ (key.2 = 2 ∧ (j = 2 ∨ j = 3))
    | _ => key.2 = 0

/-- Each actual alternative has one primary key, including at the joins. -/
theorem unique_assignment (hd : Domain n k h) (hj : 1 ≤ j) (hj' : j ≤ 3) :
    ∃! key, Assigned n k h j key := by
  have spec (r : Provider) (a : ℕ) :
      Assigned n k h j (r, a) ↔ provider n k h = r ∧ code r j = a := by
    unfold Assigned
    rw [provider_iff hd]
    cases r <;> simp [code, eq_comm]
    omega
  let r := provider n k h
  refine ⟨(r, code r j), (spec r _).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨s, a⟩ ha
  obtain ⟨hs, he⟩ := (spec s a).mp ha
  exact Prod.ext hs.symm (he.symm.trans (congrArg (fun t => code t j) hs.symm))

/-- The four archived rectangles after removing the separate tests.
The last summand accounts for the k=4 spill from the 181–188 records. -/
def ArchivedEarly (n k h : ℕ) : Prop :=
  (((n ≤ 181 ∧ 4 ≤ k ∧ h ≤ 11) ∨
    (182 ≤ n ∧ n ≤ 209 ∧ 5 ≤ k ∧ h ≤ 11) ∨
    (210 ≤ n ∧ n ≤ 243 ∧ 5 ≤ k ∧ h ≤ 12) ∨
    (244 ≤ n ∧ n ≤ 257 ∧ 6 ≤ k ∧ h ≤ 12)) ∧
    ¬ (n ≤ 168 ∧ 8 ≤ k ∧ h = 11) ∧
    ¬ (169 ≤ n ∧ n ≤ 186 ∧ k = 11 ∧ h = 11) ∧
    ¬ (210 ≤ n ∧ k = 12 ∧ h = 12) ∧
    ¬ (210 ≤ n ∧ n ≤ 243 ∧ k = 5)) ∨
  (182 ≤ n ∧ n ≤ 188 ∧ k = 4 ∧ h ≤ 11)

set_option maxHeartbeats 400000 in
/-- The early overlap is exactly the indicated three slices at k=4,5,6. -/
theorem early_overlap (hd : Domain n k h) :
    ArchivedEarly n k h ↔ Region n k h .early ∨
      (k = 4 ∧ n ≤ 188 ∧ h ≤ 11) ∨ (k = 5 ∧ n ≤ 209 ∧ h ≤ 11) ∨
      (k = 6 ∧ n ≤ 257 ∧ h ≤ ceiling n) := by
  obtain ⟨_, _, h4, hkh, _⟩ := hd
  simp only [ArchivedEarly, Region]
  constructor
  · rintro (⟨rect, ex₁, ex₂, ex₃, ex₄⟩ | ⟨_, hn, hk, hh⟩)
    · have limits : n ≤ 257 ∧ k ≤ 11 ∧ h ≤ ceiling n := by
        clear ex₁ ex₂ ex₄
        unfold ceiling
        split_ifs <;> omega
      obtain ⟨hn, hk, hh⟩ := limits
      by_cases h7 : 7 ≤ k
      · exact .inl ⟨hn, h7, hk, hh, ex₁, ex₂⟩
      right
      clear ex₁ ex₂ ex₃
      have small : k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases small with e | e | e
      · exact .inl ⟨e, by omega, by omega⟩
      · exact .inr (.inl ⟨e, by omega, by omega⟩)
      · exact .inr (.inr ⟨e, hn, hh⟩)
    · exact .inr (.inl ⟨hk, hn, hh⟩)
  have restore (hk : 6 ≤ k) (hn : n ≤ 257) (hh : h ≤ ceiling n) :
      (n ≤ 181 ∧ 4 ≤ k ∧ h ≤ 11) ∨
      (182 ≤ n ∧ n ≤ 209 ∧ 5 ≤ k ∧ h ≤ 11) ∨
      (210 ≤ n ∧ n ≤ 243 ∧ 5 ≤ k ∧ h ≤ 12) ∨
      (244 ≤ n ∧ n ≤ 257 ∧ 6 ≤ k ∧ h ≤ 12) := by
    by_cases h₁ : n ≤ 209
    · simp [ceiling, h₁] at hh
      by_cases h₂ : n ≤ 181
      · exact .inl ⟨h₂, h4, hh⟩
      · exact .inr (.inl ⟨by omega, h₁, by omega, hh⟩)
    · simp [ceiling, h₁, hn] at hh
      by_cases h₂ : n ≤ 243
      · exact .inr (.inr (.inl ⟨by omega, h₂, by omega, hh⟩))
      · exact .inr (.inr (.inr ⟨by omega, hn, hk, hh⟩))
  rintro (⟨hn, hk, hk', hh, ex₁, ex₂⟩ | ⟨hk, hn, hh⟩ | ⟨hk, hn, hh⟩ | ⟨hk, hn, hh⟩)
  · exact .inl ⟨restore (by omega) hn hh, ex₁, ex₂, by omega, by omega⟩
  · by_cases hn' : n ≤ 181
    · exact .inl ⟨.inl ⟨hn', h4, hh⟩, by omega, by omega, by omega, by omega⟩
    · exact .inr ⟨by omega, hn, hk, hh⟩
  · refine .inl ⟨?_, by omega, by omega, by omega, by omega⟩
    by_cases hn' : n ≤ 181
    · exact .inl ⟨hn', h4, hh⟩
    · exact .inr (.inl ⟨by omega, hn, by omega, hh⟩)
  · exact .inl ⟨restore (by omega) hn hh, by omega, by omega, by omega, by omega⟩

/-- The late archive keeps k=6 up to and including board 283. -/
def ArchivedLate (n k h : ℕ) : Prop :=
  258 ≤ n ∧ (if n ≤ 283 then 6 else 7) ≤ k ∧ k ≤ 14 ∧ h ≤ 15

theorem late_overlap (hd : Domain n k h) :
    ArchivedLate n k h ↔ Region n k h .late ∨
      (258 ≤ n ∧ n ≤ 283 ∧ k = 6 ∧ h ≤ 15) := by
  unfold Domain at hd
  simp only [ArchivedLate, Region]
  split_ifs <;> omega

/-- Exactly the geometric remainder after taking the small direct tests. -/
theorem geometric_iff (hd : Domain n k h) :
    (provider n k h = .early ∨ provider n k h = .late) ↔
      7 ≤ k ∧ (ArchivedEarly n k h ∨ ArchivedLate n k h) := by
  rw [provider_iff hd, provider_iff hd, early_overlap hd, late_overlap hd]
  constructor
  · rintro (he | hl)
    · exact ⟨he.2.1, .inl (.inl he)⟩
    · exact ⟨hl.2.1, .inr (.inl hl)⟩
  · rintro ⟨hk, he | hl⟩
    · rcases he with he | ⟨hk', _⟩ | ⟨hk', _⟩ | ⟨hk', _⟩
      · exact .inl he
      · omega
      · omega
      · omega
    · rcases hl with hl | ⟨_, _, hk', _⟩
      · exact .inr hl
      · omega

open WorstPoint

/-- Transfer to the two actual avoiders. Use W for the three cases of
lg:witness on this family. The geometric hypotheses are needed only on the
k ≥ 7 portion of the archive. In particular the late calculation has two
obligations, one of which treats either terminal alternative. At threshold
fifteen it suffices to prove the fixed-pair test, without assuming its
two-anchor premise separately. -/
theorem bound_of_providers {F : Family} {c u : ℤ} {B Y : Block}
    (w : Witness F n c B) (s : Second F c u Y)
    (hn : 150 ≤ n) (hn' : n ≤ 299)
    (hk : 4 ≤ Y.card) (hh : B.card ≤ 1 + n / 2)
    (W : ℕ → Prop) (alt : W 1 ∨ W 2 ∨ W 3)
    (high : ceiling n < B.card → F.card ≤ szabo n)
    (fourhigh : n ≤ 181 → Y.card = 4 → B.card ≤ 11 → F.card ≤ szabo n)
    (short : 182 ≤ n → Y.card = 4 → B.card ≤ ceiling n → F.card ≤ szabo n)
    (window : n ≤ 199 → 5 ≤ Y.card → Y.card ≤ 6 → B.card ≤ 11 → F.card ≤ szabo n)
    (scalar : 200 ≤ n → 5 ≤ Y.card → Y.card ≤ 6 → B.card ≤ ceiling n →
      F.card ≤ szabo n)
    (block11 : n ≤ 168 → 8 ≤ Y.card → B.card = 11 → F.card ≤ szabo n)
    (eleven : 169 ≤ n → n ≤ 186 → Y.card = 11 → B.card = 11 → F.card ≤ szabo n)
    (twelve : 210 ≤ n → n ≤ 257 → Y.card = 12 → B.card = 12 → F.card ≤ szabo n)
    (fixed : 258 ≤ n → c ≠ u → (∀ S ∈ F, S.card < 15 → c ∈ S ∧ u ∈ S) →
      F.card ≤ szabo n)
    (early : 7 ≤ Y.card → ArchivedEarly n Y.card B.card →
      ∀ a : ℕ, 1 ≤ a → a ≤ 3 → W a → F.card ≤ szabo n)
    (lateFirst : 7 ≤ Y.card → ArchivedLate n Y.card B.card →
      W 1 → F.card ≤ szabo n)
    (lateTerminal : 7 ≤ Y.card → ArchivedLate n Y.card B.card →
      W 2 ∨ W 3 → F.card ≤ szabo n) :
    F.card ≤ szabo n := by
  obtain ⟨T, hT, hu, hsize⟩ := w.others u
  have hkh := (s.lower T (mem_avoids.mpr ⟨hT, hu⟩)).trans hsize
  have hd : Domain n Y.card B.card := ⟨hn, hn', hk, hkh, hh⟩
  suffices ∀ r : Provider, Region n Y.card B.card r → F.card ≤ szabo n from
    this _ ((provider_iff hd _).mp rfl)
  intro r hr
  cases r with
  | high => exact high hr
  | fourhigh => exact fourhigh hr.1 hr.2.1 hr.2.2
  | short => exact short hr.1 hr.2.1 hr.2.2
  | window => exact window hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  | scalar => exact scalar hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  | block11 => exact block11 hr.1 hr.2.1 hr.2.2
  | eleven => exact eleven hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  | twelve => exact twelve hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  | threshold15 =>
    obtain ⟨ht, hy, hb⟩ := hr
    apply fixed ht s.diff
    intro S hS hlt
    constructor
    · by_contra hc
      have hle := w.lower S (mem_avoids.mpr ⟨hS, hc⟩)
      omega
    · by_contra hu'
      have hle := s.lower S (mem_avoids.mpr ⟨hS, hu'⟩)
      omega
  | early =>
    have run := early hr.2.1 ((early_overlap hd).mpr (.inl hr))
    rcases alt with h₁ | h₂ | h₃
    · exact run 1 (by decide) (by decide) h₁
    · exact run 2 (by decide) (by decide) h₂
    · exact run 3 (by decide) (by decide) h₃
  | late =>
    have ha := (late_overlap hd).mpr (.inl hr)
    rcases alt with h₁ | h₂₃
    · exact lateFirst hr.2.1 ha h₁
    · exact lateTerminal hr.2.1 ha h₂₃

end Conjectures.Erdos272.Middle.UpperIndex
