module

public import LeanNext.HeightFifteenThreeWire

/-!
Lemma lg:denominator and Proposition lg:high, paper/tex/large.tex.
At size fifteen, if one to three terms belong to foreign residues,
every long window is confined to the residue of the chosen core.
The core length itself cuts the number of windows at j ≥ 9.
The single mixed window allowed at j = 6 for r = 3 costs two units.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightFifteenThreeRates
open Finset TriplePrice
open GapCount (A)
open TotientTail (grids mem_grids)
open HeightFifteenThreeWire (on_residue)
open scoped Classical BigOperators
noncomputable section

variable {X P U : Block} {j r : ℕ}

private def capacity (r j : ℕ) : ℕ :=
  if 9 ≤ j then 12-j else
  if 2*r < j then A (15-r) j else
  if r = 3 ∧ j = 6 then A 12 6 + 1 else A 15 j

private theorem price (pos : 1 ≤ r) (small : r ≤ 3) :
    144 ≤ ∑ j ∈ Ico 2 15, j.totient * (A 15 j - capacity r j) := by
  interval_cases r <;> decide

private theorem hi (hu : Longest U P) (small : U.card ≤ 14) (core : P.card ≤ 12)
    (big : 9 ≤ j) : (grids U j).card ≤ 12-j := by
  by_cases ne : (grids U j).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  obtain ⟨Q,hq⟩ := ne
  obtain ⟨sub,sz,ap⟩ := mem_grids.mp hq
  have l := card_le_card sub
  have h := hu.longest sub ap
  have cost := GramBridge.deficit hu (j := j) (by omega) (by omega) (.inl (by omega))
  rw [LargeHeight.one_step (by omega : j ≤ U.card) (by omega)] at cost
  have cap := Denominator.count_le U j (by omega)
  rw [LargeHeight.one_step (by omega : j ≤ U.card) (by omega)] at cap
  omega

private theorem count (hp : Longest X P) (size : X.card = 15) (core : P.card ≤ 12)
    (eq : U = HeightFifteenThreeWire.residue X (step P) (lo P)) (ex : X.card = U.card+r)
    (pos : 1 ≤ r) (small : r ≤ 3) (low : 2 ≤ j) :
    (grids X j).card ≤ capacity r j := by
  have inside : U ⊆ X := by rw [eq]; exact filter_subset ..
  have hu : Longest U P := by
    refine ⟨?_,hp.ap,fun _ sub ap => hp.longest (sub.trans inside) ap⟩
    intro x hx
    rw [eq]
    exact mem_filter.mpr ⟨hp.sub hx,hp.ap.line.divides (lo_mem hp.ap.ne) hx⟩
  have cap := Denominator.count_le U j (by omega)
  unfold capacity
  split
  next high =>
    exact (card_le_card (on_residue eq ex (by omega : 2*r < j))).trans
      (hi hu (by omega) core high)
  split
  next long =>
    rw [show 15-r = U.card by omega]
    exact (card_le_card (on_residue eq ex long)).trans cap
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    have one := HeightFifteenThreeWire.unique (r := 3) eq ex (by decide)
    have n : U.card = 12 := by omega
    rw [n] at cap
    have split := card_sdiff_add_card_inter (grids X 6) (grids U 6)
    have incl := card_le_card (inter_subset_right :
      grids X 6 ∩ grids U 6 ⊆ grids U 6)
    change (grids X 6 \ grids U 6).card ≤ 1 at one
    omega
  have original := Denominator.count_le X j (by omega)
  rwa [size] at original

theorem bound (hp : Longest X P) (size : X.card = 15) (core : P.card ≤ 12)
    (eq : U = HeightFifteenThreeWire.residue X (step P) (lo P)) (ex : X.card = U.card+r)
    (pos : 1 ≤ r) (small : r ≤ 3) : 144 ≤ (privateSet X).card := by
  rw [Denominator.private_eq,size]
  refine (price pos small).trans ?_
  apply sum_le_sum
  intro j hj
  have cap := count hp size core eq ex pos small (mem_Ico.mp hj).1
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left cap _)

end
end Conjectures.Erdos272.Middle.HeightFifteenThreeRates
