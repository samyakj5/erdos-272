module

public import LeanNext.ADWidth
public import LeanNext.ADOuter
public import LeanNext.ADMixedTight

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two.
At heights eight and nine, use either two active steps forcing long
right reach, or the corresponding omitted terms in the mixed charge. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADShortBand
open Finset WorstPoint ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n d h k q : ℕ} {c u : ℤ}

def price (h q d : ℕ) := if d = 1 then 12200 else if d = 2 then q
    else if 9 ≤ h then 5620 else 6000

def extra (n h k q d : ℕ) :=
  if d ≤ 6 then
    if k = 0 ∨ d = 5 ∨ k = d ∨ (h = 8 ∧ d = 6) then 0
    else price h q d - ADMultiGate.rate ((n-1)/d)
  else 115*StarEarly.fee n h d

def expense (n h k q : ℕ) :=
  (∑ d ∈ Icc 1 n, ADMulti.rate k ((n-1)/d)) + ∑ d ∈ Icc 1 n, extra n h k q d

def SecondCharge (F : Family) (n : ℕ) (c : ℤ) (q : ℕ) : Prop :=
  ∀ B : Finset ℕ, 2 ∈ StarEarly.active F c →
    ADMultiCharge.Slot F n c B 2 (q-ADMultiGate.rate ((n-1)/2))

theorem mixed (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n) (hu : n ≤ 139)
    (second : SecondCharge F n c q) (B : Finset ℕ) (act : d ∈ StarEarly.active F c) :
    ADMultiCharge.Slot F n c B d (price W.card q d - ADMultiGate.rate ((n-1)/d)) := by
  obtain ⟨hd,_⟩ := mem_Icc.mp (mem_filter.mp act).1
  unfold price
  by_cases one : d = 1
  · rw [ite_eq_left one]
    exact ADMultiCharge.mixed_price w hr (by omega) B act
  rw [ite_eq_right one]
  by_cases two : d = 2
  · rw [ite_eq_left two]
    subst d
    exact second B act
  rw [ite_eq_right two]
  have cost : ADMultiCharge.SlotAt (fun _ => 0) F n c B d (if 9 ≤ W.card then 5620 else 6000) := by
    split
    next hi => exact ADMixedTight.slot5620 w hr hn hu hi B act (by omega)
    exact ADMixedTight.slotAny w hr hu B act (by omega)
  obtain ⟨R,hR,label,hp⟩ := cost
  refine ⟨R,hR,label,?_⟩
  dsimp only at hp
  omega

theorem charge (w : Witness F n c W) (hr : Right F c) (hn : 100 ≤ n) (hu : n ≤ 139)
    (hm : 8 ≤ W.card) (v : ADMulti.Valid F c k) (second : SecondCharge F n c q)
    (a : 5 ∉ StarEarly.active F c) (b : W.card = 8 → 6 ∉ StarEarly.active F c) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + expense n W.card k q := by
  obtain ⟨B,ho,hq,reserve⟩ := ADOuter.outside w hn hu hm
  refine ADMultiCharge.aggregateAt (ADMulti.rate k) w hn (extra n W.card k q)
    ho hq reserve ?_ ?_
  · intro i hi
    rcases v with ⟨zero,empty⟩|⟨nz,ne,absent⟩
    · rw [ADMulti.rate,ite_eq_left zero]
      exact ADWide.through_price w (by omega) B hi (fun h => (empty ⟨i,h⟩).elim)
    rw [ADMulti.rate,ite_eq_right nz]
    by_cases act : i ∈ StarEarly.active F c
    case neg =>
      exact ADMultiCharge.through_price w hr (by omega) ne B hi (fun h => (act h).elim)
    have paid : ¬(k=0 ∨ i=5 ∨ k=i ∨ (W.card=8 ∧ i=6)) := by
      rintro (z|rfl|eq|⟨e,rfl⟩)
      · exact nz z
      · exact a act
      · exact absent (eq.symm ▸ act)
      exact b e act
    rw [ite_eq_left act,extra,ite_eq_left (mem_Icc.mp (mem_filter.mp act).1).2,ite_eq_right paid]
    exact mixed w hr hn hu second B act
  intro i hi
  rw [extra,ite_eq_right (show ¬i≤6 by omega)]
  exact Nat.mul_le_mul_left _ (StarEarly.visit_fee w (by omega) (by omega))

def check (n h k q : ℕ) : Bool :=
  let base := ADFinal.total (fun d => ADMulti.rate k ((n-1)/d)) n
  ADSharpHigh.test n h (base+ADFinal.total (extra n h k q) n) (n-4)

theorem absent (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 139) (hm : 8 ≤ W.card)
    (second : SecondCharge F n c q) (five : 5 ∉ StarEarly.active F c)
    (six : W.card=8 → 6 ∉ StarEarly.active F c)
    (skip : k ∉ StarEarly.active F c) (nonzero : k ≠ 0)
    (empty : check n W.card 0 q = true) (part : check n W.card k q = true) :
    F.card ≤ szabo n := by
  have close {i : ℕ} (val : ADMulti.Valid F c i) (ok : check n W.card i q = true) :
      F.card ≤ szabo n := by
    have cost := charge w hr hn hu hm val second five six
    simp only [check,ADFinal.total_eq] at ok
    exact ADSharpHigh.priced_bound w r hk hn (by omega) (by omega)
      cost (CoreDivisors.price_lt w (by omega)) (by omega) (ADSharpHigh.test_ok ok)
  by_cases active : (StarEarly.active F c).Nonempty
  · exact close (.inr ⟨nonzero,active,skip⟩) part
  exact close (.inl ⟨rfl,active⟩) empty

def rowEight (n q : ℕ) : Prop :=
  ADWidth.test n 8 8 5 5 = true ∧ ADWidth.test n 8 8 6 6 = true ∧
  ADWidth.test n 8 8 3 4 = true ∧ check n 8 0 q = true ∧
  check n 8 3 q = true ∧ check n 8 4 q = true

def rowNine (n q : ℕ) : Prop :=
  ADWidth.test n 9 9 5 5 = true ∧ ADWidth.test n 9 9 4 6 = true ∧
  check n 9 0 q = true ∧ check n 9 4 q = true ∧ check n 9 6 q = true

instance (n q : ℕ) : Decidable (rowEight n q) := by unfold rowEight; infer_instance
instance (n q : ℕ) : Decidable (rowNine n q) := by unfold rowNine; infer_instance

theorem eight_at (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 139) (hm : W.card = 8)
    (second : SecondCharge F n c q) (test : rowEight n q) :
    F.card ≤ szabo n := by
  obtain ⟨a,b,ab,empty,three,four⟩ := test
  rw [← hm] at empty three four
  have direct {i j : ℕ} (hi : i ∈ StarEarly.active F c) (hj : j ∈ StarEarly.active F c)
      (test_ok : ADWidth.test n 8 8 i j = true) : F.card ≤ szabo n := by
    apply ADWidth.from_test (k := 8) w hr r hk hn (by omega) hi hj (by decide) (by omega)
    rwa [hm]
  by_cases five : 5 ∈ StarEarly.active F c
  · exact direct five five a
  by_cases six : 6 ∈ StarEarly.active F c
  · exact direct six six b
  by_cases h3 : 3 ∈ StarEarly.active F c
  case neg =>
    exact absent w hr r hk hn hu (by omega) second five (fun _ => six) h3 (by decide) empty three
  by_cases h4 : 4 ∈ StarEarly.active F c
  · exact direct h3 h4 ab
  exact absent w hr r hk hn hu (by omega) second five (fun _ => six) h4 (by decide) empty four

theorem nine_at (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hu : n ≤ 139) (hm : W.card = 9)
    (second : SecondCharge F n c q) (test : rowNine n q) :
    F.card ≤ szabo n := by
  obtain ⟨a,ab,empty,four,six⟩ := test
  rw [← hm] at empty four six
  have direct {i j : ℕ} (hi : i ∈ StarEarly.active F c) (hj : j ∈ StarEarly.active F c)
      (test_ok : ADWidth.test n 9 9 i j = true) : F.card ≤ szabo n := by
    apply ADWidth.from_test (k := 9) w hr r hk hn (by omega) hi hj (by decide) (by omega)
    rwa [hm]
  by_cases five : 5 ∈ StarEarly.active F c
  · exact direct five five a
  by_cases h4 : 4 ∈ StarEarly.active F c
  case neg =>
    exact absent w hr r hk hn hu (by omega) second five (by omega) h4 (by decide) empty four
  by_cases h6 : 6 ∈ StarEarly.active F c
  · exact direct h4 h6 ab
  exact absent w hr r hk hn hu (by omega) second five (by omega) h6 (by decide) empty six

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

private theorem low : ∀ n ∈ Icc 117 123, rowEight n 12200 := by decide +kernel
private theorem high : ∀ n ∈ Icc 119 123, n ≠ 121 → rowNine n 12200 := by decide +kernel
end

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 117 ≤ n) (hu : n ≤ 123)
    (hm : W.card = 8 ∨ W.card = 9 ∧ 119 ≤ n ∧ n ≠ 121) : F.card ≤ szabo n := by
  have second : SecondCharge F n c 12200 :=
    fun B act => ADMultiCharge.mixed_price w hr (by omega) B act
  rcases hm with a|⟨a,b,d⟩
  · exact eight_at w hr r hk (by omega) (by omega) a second (low n (mem_Icc.mpr ⟨hn,hu⟩))
  exact nine_at w hr r hk (by omega) (by omega) a second (high n (mem_Icc.mpr ⟨b,hu⟩) d)

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 117 ≤ n) (hu : n ≤ 123)
    (hm : W.card = 8 ∨ W.card = 9 ∧ 119 ≤ n ∧ n ≠ 121) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm)
  rwa [reflect_card] at rev

end
end Conjectures.Erdos272.Middle.ADShortBand
