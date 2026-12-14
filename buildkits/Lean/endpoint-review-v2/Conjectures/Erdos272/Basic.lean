module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.Zify

/-! Arithmetic progression intersections. Ground sets, progressions and private triples. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


abbrev Block := Finset ℤ
abbrev Family := Finset Block
def board (n : ℕ) : Block := Icc 1 (n : ℤ)

variable {n d e : ℕ} {S T U : Block} {F : Family} {a b c x y z : ℤ}

@[simp] theorem mem_board : x ∈ board n ↔ 1 ≤ x ∧ x ≤ n := mem_Icc

@[simp] theorem card_board (n : ℕ) : (board n).card = n := by
  simp [board, Int.card_Icc]

def lo (s : Block) : ℤ := if h : s.Nonempty then s.min' h else 0
def hi (s : Block) : ℤ := if h : s.Nonempty then s.max' h else 0

theorem lo_mem (h : S.Nonempty) : lo S ∈ S := by
  rw [lo, dite_eq_left h]
  exact min'_mem .. 

theorem hi_mem (h : S.Nonempty) : hi S ∈ S := by
  rw [hi, dite_eq_left h]
  exact max'_mem ..

theorem lo_le (h : x ∈ S) : lo S ≤ x := by
  rw [lo, dite_eq_left (show S.Nonempty from ⟨_,h⟩)]
  exact min'_le _ _ h

theorem le_hi (h : x ∈ S) : x ≤ hi S := by
  rw [hi, dite_eq_left (show S.Nonempty from ⟨_,h⟩)]
  exact le_max' _ _ h

theorem card_ge_two : 2 ≤ S.card ↔ lo S < hi S := by
  constructor
  · intro h
    by_contra! he
    have w : S.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      have := lo_le hx
      have := le_hi hx
      have := lo_le hy
      have := le_hi hy
      omega
    omega
  · intro h
    by_contra! he
    by_cases hs : S.Nonempty
    · have := card_le_one.mp (show S.card ≤ 1 by omega) _ (lo_mem hs) _ (hi_mem hs)
      omega
    · simp [lo,hi,hs] at h

theorem board_subset_iff : S ⊆ board n ↔ ∀ x ∈ S, 1 ≤ x ∧ x ≤ n :=
  ⟨fun h _ hx => mem_board.mp (h hx), fun h _ hx => mem_board.mpr (h _ hx)⟩

/-- One residue class, filled between any two of its points. -/
structure Line (s : Block) (d : ℕ) : Prop where
  pos : 0 < d
  ne : s.Nonempty
  divides : ∀ {x y : ℤ}, x ∈ s → y ∈ s → (d : ℤ) ∣ y - x
  fills : ∀ {x y z : ℤ}, x ∈ s → y ∈ s → x ≤ z → z ≤ y → (d : ℤ) ∣ z - x → z ∈ s

/-- A nonempty finite arithmetic progression, allowing one or two terms. -/
def AP (s : Block) : Prop := ∃ d : ℕ, Line s d

/-- The intersection requirement is only for distinct members. -/
def Good (f : Family) : Prop := ∀ ⦃s⦄, s ∈ f → ∀ ⦃t⦄, t ∈ f → s ≠ t → AP (s ∩ t)

def Inside (n : ℕ) (f : Family) : Prop := ∀ ⦃s⦄, s ∈ f → s ⊆ board n

def Star (f : Family) (c : ℤ) : Prop := ∀ ⦃s⦄, s ∈ f → c ∈ s

def step (s : Block) : ℕ := by
  classical
  exact if h : AP s then h.choose else 0

theorem AP.line (h : AP S) : Line S (step S) := by
  classical
  rw [step, dite_eq_left h]
  exact h.choose_spec

theorem AP.ne (h : AP S) : S.Nonempty := h.line.ne

theorem Line.ap (h : Line S d) : AP S := ⟨d,h⟩

theorem Line.mem_iff (h : Line S d) (ha : a ∈ S) :
    x ∈ S ↔ lo S ≤ x ∧ x ≤ hi S ∧ (d : ℤ) ∣ x - a := by
  refine ⟨fun hx => ⟨lo_le hx, le_hi hx, h.divides ha hx⟩, ?_⟩
  rintro ⟨l,r,k⟩
  apply h.fills (lo_mem h.ne) (hi_mem h.ne) l r
  simpa using dvd_add k (h.divides (lo_mem h.ne) ha)

theorem Line.ext (hs : Line S d) (ht : Line T d)
    (l : lo S = lo T) (r : hi S = hi T) : S = T := by
  ext x
  rw [hs.mem_iff (lo_mem hs.ne), ht.mem_iff (lo_mem ht.ne), l, r]

theorem Line.sep (h : Line S d) (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) :
    (d : ℤ) ≤ y - x := Int.le_of_dvd (by omega) (h.divides hx hy)

theorem Line.next (h : Line S d) (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) :
    x + (d : ℤ) ∈ S := by
  have := h.sep hx hy hlt
  exact h.fills hx hy (by omega) (by omega) (by simp)

theorem Line.prev (h : Line S d) (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) :
    y - (d : ℤ) ∈ S := by
  have := h.sep hx hy hlt
  apply h.fills hx hy (by omega) (by omega)
  rw [show y - d - x = y - x - d by ring]
  exact dvd_sub (h.divides hx hy) (dvd_refl _)

theorem Line.dvd_of_subset (h : Line S d) (ht : Line T e)
    (hsub : T ⊆ S) (hc : 2 ≤ T.card) : d ∣ e := by
  have a := lo_mem ht.ne
  have b := ht.next a (hi_mem ht.ne) (card_ge_two.mp hc)
  apply Int.natCast_dvd_natCast.mp
  simpa using h.divides (hsub a) (hsub b)

theorem Line.step_eq (h : Line S d) (hc : 2 ≤ S.card) : step S = d :=
  Nat.dvd_antisymm (h.ap.line.dvd_of_subset h Subset.rfl hc)
    (h.dvd_of_subset h.ap.line Subset.rfl hc)

theorem Line.inter (hs : Line S d) (ht : Line T e) (h : (S ∩ T).Nonempty) :
    Line (S ∩ T) (Nat.lcm d e) := by
  refine ⟨Nat.lcm_pos hs.pos ht.pos, h, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨xs,xt⟩ := mem_inter.mp hx
    obtain ⟨ys,yt⟩ := mem_inter.mp hy
    exact Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp (hs.divides xs ys))
      (Int.natCast_dvd.mp (ht.divides xt yt)))
  · intro x y z hx hy hxz hzy hd
    obtain ⟨xs,xt⟩ := mem_inter.mp hx
    obtain ⟨ys,yt⟩ := mem_inter.mp hy
    refine mem_inter.mpr ⟨hs.fills xs ys hxz hzy ?_, ht.fills xt yt hxz hzy ?_⟩
    · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)) hd
    · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right _ _)) hd

theorem AP.inter (hs : AP S) (ht : AP T) (h : (S ∩ T).Nonempty) : AP (S ∩ T) :=
  (hs.line.inter ht.line h).ap

def seqAP (a : ℤ) (d k : ℕ) : Block :=
  (range k).image fun i : ℕ => a + i * (d : ℤ)

theorem mem_seqAP {k : ℕ} :
    x ∈ seqAP a d k ↔ ∃ i : ℕ, i < k ∧ a + i * (d : ℤ) = x := by
  simp [seqAP]

theorem seqAP_card (a : ℤ) {k : ℕ} (hd : 0 < d) : (seqAP a d k).card = k := by
  rw [seqAP, card_image_of_injective, card_range]
  intro i j he
  dsimp at he
  have : (i : ℤ) = j := mul_right_cancel₀ (by omega : (d : ℤ) ≠ 0) (add_left_cancel he)
  omega

theorem seqAP_line (a : ℤ) {k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    Line (seqAP a d k) d := by
  have hd' : (0 : ℤ) < d := by omega
  have dvd' : ∀ {x y : ℤ}, x ∈ seqAP a d k → y ∈ seqAP a d k → (d : ℤ) ∣ y - x := by
    intro x y hx hy
    obtain ⟨i,_,rfl⟩ := mem_seqAP.mp hx
    obtain ⟨j,_,rfl⟩ := mem_seqAP.mp hy
    exact ⟨j-i, by ring⟩
  have ha : a ∈ seqAP a d k := mem_seqAP.mpr ⟨0, hk, by simp⟩
  refine ⟨hd, ⟨a,ha⟩, dvd', ?_⟩
  intro x y z hx hy h1 h2 hz
  have dvdz : (d : ℤ) ∣ z - a := by simpa using dvd_add hz (dvd' ha hx)
  obtain ⟨i,_,rfl⟩ := mem_seqAP.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_seqAP.mp hy
  obtain ⟨u,hu⟩ := dvdz
  have h3 : (i : ℤ) ≤ u := (mul_le_mul_iff_left₀ hd').mp (by nlinarith)
  have h4 : u ≤ (j : ℤ) := (mul_le_mul_iff_left₀ hd').mp (by nlinarith)
  exact mem_seqAP.mpr ⟨u.toNat, by omega, by rw [Int.toNat_of_nonneg (by omega)]; nlinarith⟩

theorem Line.exact (h : Line S d) :
    ∃ j : ℕ, hi S = lo S + j * (d : ℤ) ∧ S = seqAP (lo S) d (j+1) := by
  have ha := lo_mem h.ne
  have hb := hi_mem h.ne
  have hl := lo_le hb
  obtain ⟨m,hm⟩ := h.divides ha hb
  have hd : (0 : ℤ) < d := by exact_mod_cast h.pos
  have hm' : 0 ≤ m := nonneg_of_mul_nonneg_right (by omega : 0 ≤ (d : ℤ) * m) hd
  refine ⟨m.toNat, by rw [Int.toNat_of_nonneg hm']; nlinarith, ?_⟩
  ext x
  rw [h.mem_iff ha, mem_seqAP]
  constructor
  · rintro ⟨l,r,u,hu⟩
    have hu1 : 0 ≤ u := nonneg_of_mul_nonneg_right (by omega : 0 ≤ (d : ℤ) * u) hd
    have hu2 : u ≤ m := (mul_le_mul_iff_right₀ hd).mp (by omega)
    exact ⟨u.toNat, by omega, by rw [Int.toNat_of_nonneg hu1]; nlinarith⟩
  · rintro ⟨i,hi',rfl⟩
    have h1 : 0 ≤ (i : ℤ) * d := by positivity
    have h2 := mul_le_mul_of_nonneg_right (show (i : ℤ) ≤ m by omega) hd.le
    exact ⟨by omega, by nlinarith, ⟨i,by ring⟩⟩

theorem ap_iff (s : Block) : AP s ↔
    ∃ (a : ℤ) (d k : ℕ), 0 < d ∧ 0 < k ∧ s = seqAP a d k := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨m,_,he⟩ := h.exact
    exact ⟨lo s,d,m+1,h.pos,Nat.succ_pos _,he⟩
  · rintro ⟨a,d,k,hd,hk,rfl⟩
    exact (seqAP_line a hd hk).ap

theorem Line.width (h : Line S d) :
    hi S - lo S = ((S.card : ℤ) - 1) * d := by
  obtain ⟨m,h1,h2⟩ := h.exact
  have hc : S.card = m+1 := by conv => lhs; rw [h2, seqAP_card _ h.pos]
  rw [hc,h1]
  push_cast
  ring

theorem Line.width_ge (h : Line S d) (hx : x ∈ S) (hy : y ∈ S) :
    y - x ≤ ((S.card : ℤ) - 1) * d := by
  rw [← h.width]
  have := lo_le hx
  have := le_hi hy
  omega

theorem Line.bounds (h : Line S d) (hs : S ⊆ board n) :
    1 ≤ lo S ∧ hi S ≤ n ∧ (S.card - 1) * d < n := by
  have hl := (mem_board.mp (hs (lo_mem h.ne))).1
  have hr := (mem_board.mp (hs (hi_mem h.ne))).2
  have hcard := card_pos.mpr h.ne
  have hwidth := h.width
  have : (((S.card - 1) * d : ℕ) : ℤ) = hi S - lo S := by
    rw [hwidth, Nat.cast_mul, Nat.cast_sub hcard, Nat.cast_one]
  omega

theorem Line.step_lt (h : Line S d) (hs : S ⊆ board n) (hc : 2 ≤ S.card) : d < n := by
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) (h.bounds hs).2.2

theorem small_ap (h : S.Nonempty) (hc : S.card ≤ 2) : AP S := by
  by_cases he : lo S = hi S
  · refine ⟨1, Nat.one_pos,h, fun _ _ => by simp, ?_⟩
    intro a b c ha hb h1 h2 _
    have := lo_le ha
    have := le_hi hb
    exact (show a = c by omega) ▸ ha
  · have h1 := lo_le (hi_mem h)
    have d := show 0 < (hi S - lo S).toNat by omega
    have hold : S = {lo S, hi S} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset (lo_mem h) (singleton_subset_iff.mpr (hi_mem h))
      · simpa [he] using hc
    refine (ap_iff S).mpr ⟨lo S, _, 2, d, by decide, ?_⟩
    have t : seqAP (lo S) (hi S - lo S).toNat 2 = {lo S, hi S} := by
      rw [seqAP, show range 2 = {1,0} by decide, image_insert, image_singleton]
      simp [Int.toNat_of_nonneg (sub_nonneg.mpr h1)]
      exact Finset.pair_comm ..
    exact hold.trans t.symm

theorem ap_Icc (hab : a ≤ b) : Line (Icc a b) 1 := by
  refine ⟨Nat.one_pos, ⟨a,mem_Icc.mpr ⟨le_rfl, hab⟩⟩, fun _ _ => by simp, ?_⟩
  intro x y z hx hy h1 h2 _
  exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1.trans h1,h2.trans (mem_Icc.mp hy).2⟩

theorem Line.interval (h : Line S 1) : S = Icc (lo S) (hi S) := by
  ext x
  simp [h.mem_iff (lo_mem h.ne)]

theorem Good.meets (hf : Good F) (hs : S ∈ F) (ht : T ∈ F) (h : S ≠ T) :
    ∃ x ∈ S, x ∈ T := by
  obtain ⟨x,hx⟩ := (hf hs ht h).ne
  exact ⟨x,mem_inter.mp hx⟩

theorem Good.sub (hf : Good F) {F' : Family} (h : F' ⊆ F) : Good F' :=
  fun _ hs _ ht => hf (h hs) (h ht)

theorem Good.ne (hf : Good F) (hc : 2 ≤ F.card) (hs : S ∈ F) : S.Nonempty := by
  obtain ⟨T,hT,ht⟩ : ∃ T ∈ F, S ≠ T := by
    by_contra! hh
    have : F.card ≤ 1 := card_le_one.mpr fun x hx y hy => (hh x hx).symm.trans (hh y hy)
    omega
  obtain ⟨x,hx,-⟩ := hf.meets hs hT ht
  exact ⟨x,hx⟩

end
end Conjectures.Erdos272
