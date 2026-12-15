module

public import LeanNext.ADClip99

/-! paper/tex/pairs.tex, eq:pairs-volume. Combine the certificates
at board length 99 with the interior totient and exterior charges.
For the three smallest volumes at height 12, use the better of the
weighted charge and the plain number of certificates at each gap. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipWeight
open Finset WorstPoint CoverGraph PriceLink PairRay ADClip99
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B : Block} {n k g q t m cut j : ℕ} {c x y : ℤ}

/-! Counting the occupied interior points simultaneously with the
available exterior certificates gives a separate low-height estimate. -/

def weight (g t q u : ℕ) :=
  max (6*ADSharp.missing u) (5*value g t q u - 3*u.totient)

def score (g t q : ℕ) := ∑ u ∈ g.divisors, weight g t q u

def WPass (t q m : ℕ) := ∀ g ∈ range 99, score g t q ≤ m
instance (t q m : ℕ) : Decidable (WPass t q m) := by unfold WPass; infer_instance

theorem weight_sum (D : Finset ℕ) (sub : D ⊆ g.divisors) (t q : ℕ) :
    6*(∑ u ∈ g.divisors, if u ∈ D then 0 else ADSharp.missing u) +
      5*(∑ u ∈ D, value g t q u) ≤ score g t q + 3*(∑ u ∈ D, u.totient) := by
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      6*(if u ∈ D then 0 else ADSharp.missing u) +
        (if u ∈ D then 5*value g t q u else 0) ≤
        weight g t q u + (if u ∈ D then 3*u.totient else 0) := by
    unfold weight
    split <;> omega
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib (f := weight g t q),
    ← sum_filter,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    ← mul_sum,← mul_sum,← mul_sum] at h
  exact h

theorem weighted (data : ClassData G x y k) (lt : x < y) (inside : Inside 99 G)
    (sh : Shared G) (ne : G.Nonempty) (pass : score (y-x).natAbs t q ≤ m)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) :
    6*G.card + 6 ≤ 3*(occupied G).card + m := by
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
  have embed : board 99 ⊆ board 159 := by
    intro z hz
    have := mem_board.mp hz
    exact mem_board.mpr (by omega)
  have left := ADSharp.multiplicity data.good lt hb hw (embed hx) (embed hy) false
  have right := ADSharp.multiplicity data.good lt hb hw (embed hx) (embed hy) true
  omega

def Either (cut t q m j : ℕ) := ∀ g ∈ range 99, total cut g t q ≤ m ∨ score g t q ≤ j
instance (cut t q m j : ℕ) : Decidable (Either cut t q m j) := by
  unfold Either
  infer_instance

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem all_sizes : WPass 0 99 45 := by decide +kernel
private theorem raised : WPass 4 99 44 := by decide +kernel
private theorem mid_five : Pass 99 5 9 17 := by decide +kernel
private theorem mid_six : Pass 99 6 8 16 := by decide +kernel
private theorem mid_seven : Pass 99 7 7 14 := by decide +kernel
private theorem mid_nine : Pass 99 9 6 10 := by decide +kernel
private theorem low_five : Either 99 5 6 14 41 := by decide +kernel
private theorem low_six : Either 99 6 5 13 38 := by decide +kernel
private theorem low_seven : Either 12 7 4 12 35 := by decide +kernel

end

theorem gap_mem (data : ClassData G x y k) (lt : x < y) (inside : Inside 99 G)
    (ne : G.Nonempty) : (y-x).natAbs ∈ range 99 := by
  obtain ⟨S,hs⟩ := ne
  have := mem_board.mp (inside hs (data.left hs))
  have := mem_board.mp (inside hs (data.right hs))
  exact mem_range.mpr (by omega)

theorem local_bound (data : ClassData G x y k) (lt : x < y) (inside : Inside 99 G)
    (sh : Shared G) (ne : G.Nonempty) (pass : Either cut t q m j)
    (skip : cut ≤ (y-x).natAbs → (y-x).natAbs ∉ orders G x y)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) :
    G.card ≤ m ∨ 6*G.card+6 ≤ 3*(occupied G).card+j := by
  rcases pass _ (gap_mem data lt inside ne) with raw | cost
  · left
    have two := Nat.add_le_add (ADClip99.outer data lt inside sh ht hq false)
      (ADClip99.outer data lt inside sh ht hq true)
    rw [← sum_add_distrib] at two
    have e := two.trans (sum_le_sum fun u _ => ADClip99.capacity lt
      (show x ∈ board 99 from by
        obtain ⟨S,hs⟩ := ne
        exact inside hs (data.left hs))
      (show y ∈ board 99 from by
        obtain ⟨S,hs⟩ := ne
        exact inside hs (data.right hs)) t q u)
    have h := ADClip99.combine (g := (y-x).natAbs) (orders G x y) (filter_subset ..) skip t q
    exact (ADHeight.cover data lt sh).trans ((Nat.add_le_add (ADSharp.gaps_cost data.good lt) e).trans
      (h.trans raw))
  exact Or.inr (weighted data lt inside sh ne cost ht hq)

theorem initial (data : ClassData G x y k) (lt : x < y) (inside : Inside 99 G)
    (sh : Shared G) (ne : G.Nonempty) :
    6*G.card+6 ≤ 3*(occupied G).card+45 ∧
    (4+(occupied G).card+1 ≤ 2*k → 6*G.card+6 ≤ 3*(occupied G).card+44) := by
  have mem := gap_mem data lt inside ne
  have size : (occupied G).card ≤ k+99 := by
    have sub : occupied G ⊆ board 99 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  exact ⟨weighted data lt inside sh ne (all_sizes _ mem) (.inr rfl) size,
    fun h => weighted data lt inside sh ne (raised _ mem) (.inl h) size⟩

theorem check_mid (k j : ℕ) (pair : k = 14 ∧ j = 6 ∨ k = 15 ∧ j = 8) :
    CoreCheck 99 k (k-j) := by
  intro H a b lt inside data sh three_rows _ volume _ _
  have ne : H.Nonempty := card_pos.mp (by omega)
  have skip : 99 ≤ (b-a).natAbs → (b-a).natAbs ∉ orders H a b := by
    have := mem_range.mp (gap_mem data lt inside ne)
    omega
  have rowbound {T Q M : ℕ} (pass : Pass 99 T Q M)
      (hT : T+(occupied H).card+1 ≤ 2*k)
      (hQ : (occupied H).card ≤ k+Q) : H.card ≤ M :=
    ADClip99.bounded data lt inside sh ne skip pass (.inl hT) hQ
  obtain ⟨cost,more⟩ := initial data lt inside sh ne
  by_contra! bad
  have h4 := more (by omega)
  have h5 := rowbound mid_five (by omega) (by omega)
  have h6 := rowbound mid_six (by omega) (by omega)
  have h7 := rowbound mid_seven (by omega) (by omega)
  have h9 := rowbound mid_nine (by omega) (by omega)
  omega

theorem check_low : CoreCheck 99 12 7 := by
  intro H a b lt inside data sh three_rows _ volume _ _
  have ne : H.Nonempty := card_pos.mp (by omega)
  have skip : 99 ≤ (b-a).natAbs → (b-a).natAbs ∉ orders H a b := by
    have := mem_range.mp (gap_mem data lt inside ne)
    omega
  obtain ⟨cost,more⟩ := initial data lt inside sh ne
  by_contra! bad
  have h4 := more (by omega)
  have h5 := local_bound data lt inside sh ne low_five skip (.inl (by omega)) (by omega)
  have h6 := local_bound data lt inside sh ne low_six skip (.inl (by omega)) (by omega)
  have skip12 : 12 ≤ (b-a).natAbs → (b-a).natAbs ∉ orders H a b := by
    intro hg full
    have pad : Inside 149 H := by
      intro S hs z hz
      have := mem_board.mp (inside hs hz)
      exact mem_board.mpr (by omega)
    have ext := ADClip.occupied_full data lt pad sh full
    omega
  have h7 := local_bound data lt inside sh ne low_seven skip12 (.inl (by omega)) (by omega)
  omega

theorem five (w : Witness F n c B) (hn : 12 ≤ B.card) (hu : n ≤ 99) :
    Price ((board n).erase c) (avoidRows F c) (n-5) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu check_low
  rwa [show n-12+7 = n-5 by omega] at p

theorem six (w : Witness F n c B) (hn : 14 ≤ B.card) (hu : n ≤ 99) :
    Price ((board n).erase c) (avoidRows F c) (n-6) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check_mid 14 6 (.inl ⟨rfl,rfl⟩))
  rwa [show n-14+(14-6) = n-6 by omega] at p

theorem eight (w : Witness F n c B) (hn : 15 ≤ B.card) (hu : n ≤ 99) :
    Price ((board n).erase c) (avoidRows F c) (n-8) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check_mid 15 8 (.inr ⟨rfl,rfl⟩))
  rwa [show n-15+(15-8) = n-8 by omega] at p

end
end Conjectures.Erdos272.Middle.ADClipWeight

