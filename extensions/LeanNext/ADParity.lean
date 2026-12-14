module

public import LeanNext.UnequalOpenings

/-!
An additional deduction for the first graph branch of Proposition
prop:pairs-long, paper/tex/pairs.tex. A step-two avoider leaves at least
half of each interval uncovered. Among pairs missing this avoider,
keep only those touching the common interval of the ordinary avoiders.
This separates them from the two exterior regions in UnequalOpenings.
The same argument works at every step at least two.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADParity
open Finset WorstPoint UnequalOpenings
open scoped Classical
noncomputable section

variable {F : Family} {n d p b t u : ℕ} {c : ℤ} {B S H K C P : Block}

/-- One missing point in each disjoint consecutive pair. -/
theorem missing (line : Line S d) (hd : 2 ≤ d) (x y : ℤ) :
    (Icc x y).card / 2 ≤ (Icc x y \ S).card := by
  rw [← card_range ((Icc x y).card / 2)]
  apply count_cert (fun (i : ℕ) (z : ℤ) => x + 2*i ≤ z ∧ z ≤ x + 2*i + 1)
  · intro i hi
    have bound := mem_range.mp hi
    rw [Int.card_Icc] at bound
    by_cases h : x + 2*(i : ℤ) ∈ S
    · have miss : x + 2*(i : ℤ) + 1 ∉ S := by
        intro hh
        have dvd : d ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using line.divides h hh)
        have := Nat.le_of_dvd (by decide : 0 < 1) dvd
        omega
      exact ⟨x+2*i+1, mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),miss⟩,by omega⟩
    exact ⟨x+2*i, mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),h⟩,by omega⟩
  intro i _ j _ z _ hi hj
  omega

private theorem shift (q v : ℕ) :
    2*(q+v).choose 2 + v = 2*q.choose 2 + v*(2*q+v) := by
  have eq (m : ℕ) : 2*m.choose 2 + m = m*m := by
    have h := pairs_card (board m)
    rw [card_pairs,card_board] at h
    exact h
  nlinarith [eq q, eq (q+v)]

/-- Count pairs of P with at least one vertex in C. The two inputs
are lower bounds, so no exact parity choice at either endpoint is needed. -/
theorem touching (hp : t ≤ P.card) (hu : u ≤ (P ∩ C).card) :
    u*(2*t-u-1) ≤ 2*(pairs P \ pairs (P \ C)).card := by
  by_cases hz : u = 0
  · simp [hz]
  have partition := card_sdiff_add_card_inter P C
  have enough : u ≤ P.card := by omega
  have lower := Nat.choose_le_choose 2 (show (P \ C).card ≤ P.card-u by omega)
  have diff := card_sdiff_add_card_eq_card
    (pairs_mono (show P \ C ⊆ P from fun _ hi => (mem_sdiff.mp hi).1))
  rw [card_pairs, card_pairs] at diff
  have add := shift (P.card-u) u
  rw [Nat.sub_add_cancel enough] at add
  have prod := Nat.mul_le_mul_left u (show 2*t-u-1+1 ≤ 2*(P.card-u)+u by omega)
  rw [mul_add, mul_one] at prod
  omega

/-- Abstract form for any set of vertices away from the centre. -/
theorem reserve (w : Witness F n c B) (hs : S ∈ avoids F c)
    (sub : C ⊆ (board n).erase c)
    (hp : t ≤ ((board n \ S).erase c).card) (hu : u ≤ (C \ S).card) :
    ∃ E : Pool, E ⊆ links c (board n) ∧
      (∀ i ∈ E, i.1 ∈ C ∨ i.2 ∈ C) ∧
      (∀ i ∈ E, ¬ CoverGraph.adj F n c i.1 i.2) ∧
      u*(2*t-u-1) ≤ 2*E.card := by
  let P := (board n \ S).erase c
  have onBoard : P ⊆ (board n).erase c := by
    intro z hz
    obtain ⟨ne,h⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨ne,(mem_sdiff.mp h).1⟩
  have off : ∀ z ∈ P, z ∉ S :=
    fun _ hz => (mem_sdiff.mp (mem_erase.mp hz).2).2
  have left : C \ S ⊆ P ∩ C := by
    intro z hz
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hz
    obtain ⟨ne,hb⟩ := mem_erase.mp (sub hc)
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hb,hn⟩⟩,hc⟩
  refine ⟨pairs P \ pairs (P \ C), ?_, ?_, ?_, touching hp (hu.trans (card_le_card left))⟩
  · exact fun _ hi => pairs_mono onBoard (mem_sdiff.mp hi).1
  · intro i hi
    obtain ⟨h,hn⟩ := mem_sdiff.mp hi
    obtain ⟨hx,hy,lt⟩ := mem_pairs.mp h
    by_cases hit : i.1 ∈ C
    · exact .inl hit
    right
    by_contra miss
    exact hn (mem_pairs.mpr ⟨mem_sdiff.mpr ⟨hx,hit⟩,mem_sdiff.mpr ⟨hy,miss⟩,lt⟩)
  · intro i hi hadj
    obtain ⟨hx,hy,_⟩ := mem_pairs.mp (mem_sdiff.mp hi).1
    exact (CoverGraph.avoider_cover w hs hadj).elim (off _ hx) (off _ hy)

/-- Separation of successive points of a regular avoider suffices. -/
theorem separated (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (hs : S ∈ avoids (regular F) c) (hd : 2 ≤ step S) (small : t ≤ n/2-1) :
    ∃ E : Pool, E ⊆ links c (board n) ∧
      (∀ i ∈ E, i.1 ∈ Icc (lo H) (hi K) ∨ i.2 ∈ Icc (lo H) (hi K)) ∧
      (∀ i ∈ E, ¬ CoverGraph.adj F n c i.1 i.2) ∧
      ((Icc (lo H) (hi K)).card/2)*(2*t-(Icc (lo H) (hi K)).card/2-1) ≤ 2*E.card := by
  obtain ⟨hr,hn⟩ := mem_avoids.mp hs
  obtain ⟨hS,ap,_⟩ := mem_regular.mp hr
  have sub : Icc (lo H) (hi K) ⊆ (board n).erase c := by
    have low := (mem_board.mp w.point).1
    have start := (f.bounds H f.last).1
    have stop := (mem_board.mp (w.inside (UnequalOpenings.ordinary_sub _ _ f.first)
      (hi_mem (UnequalOpenings.ordinary_line f.first).ne))).2
    intro z hz
    have := mem_Icc.mp hz
    exact mem_erase.mpr ⟨by omega,mem_board.mpr (by omega)⟩
  have hp : (board n).card/2 ≤ (board n \ S).card := missing ap.line hd 1 n
  rw [card_board] at hp
  have hc := mem_sdiff.mpr (show c ∈ board n ∧ c ∉ S from ⟨w.point,hn⟩)
  refine reserve w (mem_avoids.mpr ⟨hS,hn⟩) sub ?_ (missing ap.line hd (lo H) (hi K))
  rw [card_erase_of_mem hc]
  omega

theorem parity_strong (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (hs : S ∈ avoids (regular F) c) (hd : step S = 2) :
    ∃ E : Pool, E ⊆ links c (board n) ∧
      (∀ i ∈ E, i.1 ∈ Icc (lo H) (hi K) ∨ i.2 ∈ Icc (lo H) (hi K)) ∧
      (∀ i ∈ E, ¬ CoverGraph.adj F n c i.1 i.2) ∧
      ((Icc (lo H) (hi K)).card/2)*(2*(n/2-1)-(Icc (lo H) (hi K)).card/2-1) ≤ 2*E.card :=
  separated w f hs hd.ge le_rfl

theorem parity (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (hs : S ∈ avoids (regular F) c) (hd : step S = 2) :
    ∃ E : Pool, E ⊆ links c (board n) ∧
      (∀ i ∈ E, i.1 ∈ Icc (lo H) (hi K) ∨ i.2 ∈ Icc (lo H) (hi K)) ∧
      (∀ i ∈ E, ¬ CoverGraph.adj F n c i.1 i.2) ∧
      ((Icc (lo H) (hi K)).card/2)*(2*((n-1)/2-1)-(Icc (lo H) (hi K)).card/2-1) ≤ 2*E.card :=
  separated w f hs hd.ge (by omega)

end
end Conjectures.Erdos272.Middle.ADParity
