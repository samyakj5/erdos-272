module

public import LeanNext.ADClipLow

/-! Weight the exterior count eight times and use its occupancy
constraint once. On the board of size 87 this gives a short chain
of simultaneous price bounds at heights fifteen to eighteen. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipNine
open Finset WorstPoint CoverGraph PriceLink PairRay ADClip87
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B : Block} {n k g q t m cut j : ℕ} {c x y : ℤ}

/-! Counting the occupied interior points simultaneously with the
available exterior certificates gives a separate low-height estimate. -/

def weight (g t q u : ℕ) :=
  max (9*ADSharp.missing u) (8*value g t q u - 3*u.totient)

def score (g t q : ℕ) := ∑ u ∈ g.divisors, weight g t q u

def WPass (t q m : ℕ) := ∀ g ∈ range 87, score g t q ≤ m
instance (t q m : ℕ) : Decidable (WPass t q m) := by unfold WPass; infer_instance

theorem weight_sum (D : Finset ℕ) (sub : D ⊆ g.divisors) (t q : ℕ) :
    9*(∑ u ∈ g.divisors, if u ∈ D then 0 else ADSharp.missing u) +
      8*(∑ u ∈ D, value g t q u) ≤ score g t q + 3*(∑ u ∈ D, u.totient) := by
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      9*(if u ∈ D then 0 else ADSharp.missing u) +
        (if u ∈ D then 8*value g t q u else 0) ≤
        weight g t q u + (if u ∈ D then 3*u.totient else 0) := by
    unfold weight
    split <;> omega
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib (f := weight g t q),
    ← sum_filter,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    ← mul_sum,← mul_sum,← mul_sum] at h
  exact h

theorem weighted (data : ClassData G x y k) (lt : x < y) (inside : Inside 87 G)
    (sh : Shared G) (ne : G.Nonempty) (pass : score (y-x).natAbs t q ≤ m)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) :
    9*G.card + 6 ≤ 3*(occupied G).card + m := by
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have two := Nat.add_le_add (outer data lt inside sh ht hq false)
    (outer data lt inside sh ht hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => capacity lt hx hy t q u)
  have h := weight_sum (g := (y-x).natAbs) (orders G x y) (filter_subset ..) t q
  have holes := ADSharp.gaps_cost data.good lt
  have cov := ADHeight.cover data lt sh
  let W := ((occupied G).erase x).erase y
  have hb : OffBoard G W x y :=
    fun T ht z hz zx zy => mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,row_sub ht hz⟩⟩
  have hw : W ⊆ board 159 := by
    intro z hz
    obtain ⟨T,hT,hz'⟩ := mem_biUnion.mp (mem_erase.mp (mem_erase.mp hz).2).2
    have := mem_board.mp (inside hT hz')
    exact mem_board.mpr (by omega)
  have hi : (∑ u ∈ orders G x y, u.totient) ≤ (interior W x y).card :=
    interior_count lt hb
  have regions := count_regions W lt
  have hsize : W.card + 2 = (occupied G).card := by
    have h1 := row_sub hs (data.left hs)
    have h2 : y ∈ (occupied G).erase x := mem_erase.mpr ⟨data.ne.symm,row_sub hs (data.right hs)⟩
    have hn := card_pos.mpr (show ((occupied G).erase x).Nonempty from ⟨y,h2⟩)
    unfold W
    rw [card_erase_of_mem h2,card_erase_of_mem h1]
    rw [card_erase_of_mem h1] at hn
    omega
  have embed : board 87 ⊆ board 159 := by
    intro z hz
    have := mem_board.mp hz
    exact mem_board.mpr (by omega)
  have left := ADSharp.multiplicity data.good lt hb hw (embed hx) (embed hy) false
  have right := ADSharp.multiplicity data.good lt hb hw (embed hx) (embed hy) true
  omega

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem initial : WPass 0 87 92 := by decide +kernel
private theorem raised : WPass 4 12 81 := by decide +kernel
private theorem first : Pass 87 6 11 16 := by decide +kernel
private theorem second : Pass 24 6 9 14 := by decide +kernel
private theorem third : Pass 87 8 7 10 := by decide +kernel

end

def Targets (k j : ℕ) : Prop :=
  (k = 15 ∧ j = 9) ∨ (k = 16 ∧ j = 10) ∨ (k = 17 ∧ j = 12) ∨ (k = 18 ∧ j = 13)

theorem check (k j : ℕ) (pairs : Targets k j) : CoreCheck 87 k (k-j) := by
  intro H a b lt inside data sh three_rows _ volume _ _
  have ne : H.Nonempty := card_pos.mp (by omega)
  have size : (occupied H).card ≤ k+87 := by
    have sub : occupied H ⊆ board 87 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  have mem := ADClipLow.gap_mem data lt inside ne
  have skip : 87 ≤ (b-a).natAbs → (b-a).natAbs ∉ orders H a b := by
    have := mem_range.mp mem
    omega
  unfold Targets at pairs
  by_contra! bad
  have budget := weighted data lt inside sh ne (initial _ mem) (.inr rfl) size
  have more := weighted data lt inside sh ne (raised _ mem) (.inl (by omega)) (by omega)
  have one := ADClip87.bounded data lt inside sh ne skip first (.inl (by omega)) (by omega)
  have skip24 : 24 ≤ (b-a).natAbs → (b-a).natAbs ∉ orders H a b := by
    intro hg full
    have pad : Inside 149 H := by
      intro S hs z hz
      have := mem_board.mp (inside hs hz)
      exact mem_board.mpr (by omega)
    have ext := ADClip.occupied_full data lt pad sh full
    omega
  have two := ADClip87.bounded data lt inside sh ne skip24 second (.inl (by omega)) (by omega)
  have three := ADClip87.bounded data lt inside sh ne skip third (.inl (by omega)) (by omega)
  omega

theorem cost (w : Witness F n c B) (hn : k ≤ B.card) (hu : n ≤ 87) (pairs : Targets k j) :
    Price ((board n).erase c) (avoidRows F c) (n-j) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check k j pairs)
  unfold Targets at pairs
  rwa [show n-k+(k-j) = n-j by omega] at p

theorem nine (w : Witness F n c B) (hn : 15 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-9) :=
  cost w hn hu (by unfold Targets; decide)

theorem ten (w : Witness F n c B) (hn : 16 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-10) :=
  cost w hn hu (by unfold Targets; decide)

theorem twelve (w : Witness F n c B) (hn : 17 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-12) :=
  cost w hn hu (by unfold Targets; decide)

theorem thirteen (w : Witness F n c B) (hn : 18 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-13) :=
  cost w hn hu (by unfold Targets; decide)

end
end Conjectures.Erdos272.Middle.ADClipNine

