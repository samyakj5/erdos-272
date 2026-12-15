module

public import LeanNext.LargeHeightGapRate

/-!
Exact short suffixes of the two local charges for Proposition lg:high,
paper/tex/large.tex. The tail from size fifty is bounded by the verified
quadratic lower bounds. Every entry used below fifty is evaluated by
the kernel from the totient definition.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightAnyExact
open Finset TriplePrice
open LargeHeightRate (evaluate evaluate_eq charged)
open UnequalHigh (pairCount pair_eq)
open scoped BigOperators Classical
noncomputable section

variable {h m i : ℕ} {X P : Block}

def least (f : ℕ → ℕ) (h : ℕ) : ℕ → ℕ
  | 0 => f h
  | j+1 => min (least f h j) (f (h+(j+1)))

theorem member (f : ℕ → ℕ) (lo : h ≤ m) (hi : m ≤ h+i) :
    least f h i ≤ f m := by
  induction i with
  | zero =>
    obtain rfl : h = m := by omega
    exact le_rfl
  | succ i ih =>
    rw [least]
    by_cases eq : m = h+(i+1)
    · rw [eq]; exact min_le_right _ _
    exact (min_le_left ..).trans (ih (by omega))

def single (m : ℕ) :=
  evaluate m 1 ((m+2)/2) (m-(m+2)/2)

def several (m : ℕ) :=
  min (evaluate m 2 ((m+3)/2) (m-(m+3)/2))
      (evaluate m 3 ((2*m+2)/3) (m-(2*m+2)/3))

def high (h : ℕ) :=
  min (pairCount (h-1)-(h-1)/2)
    (min (LargeHeightRate.high 50) (least several h (49-h)))

def low (h : ℕ) :=
  min (high h) (min (LargeHeightRate.low 50) (least single h (49-h)))

theorem basic (hp : Longest X P) (one : X.card = P.card+1)
    (size : 10 ≤ h) (lo : h ≤ X.card) (up : X.card ≤ 299) :
    low h ≤ (privateSet X).card := by
  unfold low
  by_cases big : 50 ≤ X.card
  · exact (min_le_right ..).trans ((min_le_left ..).trans
      (LargeHeightRate.one hp one (by decide : 30 ≤ 50) big up))
  have ok := member (i := 49-h) single lo (by omega)
  refine (min_le_right ..).trans ((min_le_right ..).trans (ok.trans ?_))
  rw [single,evaluate_eq _ _ (by omega) (by omega)]
  exact charged hp (by omega) (by omega) (by omega) (.inr (by omega))

theorem full (hp : Longest X P) (more : P.card+2 ≤ X.card)
    (size : 10 ≤ h) (lo : h ≤ X.card) (up : X.card ≤ 299) :
    high h ≤ (privateSet X).card := by
  unfold high
  by_cases big : 50 ≤ X.card
  · exact (min_le_right ..).trans ((min_le_left ..).trans
      (LargeHeightRate.more hp more (by decide : 30 ≤ 50) big up))
  have ok := member (i := 49-h) several lo (by omega)
  refine (min_le_right ..).trans ((min_le_right ..).trans (ok.trans ?_))
  rw [several,evaluate_eq (a := (X.card+3)/2) _ _ (by omega) (by omega),
    evaluate_eq (a := (2*X.card+2)/3) _ _ (by omega) (by omega)]
  by_cases two : X.card = P.card+2
  · exact (min_le_left ..).trans
      (charged hp more (by omega) (by omega) (.inr (by omega)))
  exact (min_le_right ..).trans
    (charged hp (by omega) (by omega) (by omega) (.inl (by omega)))

theorem baseline (bad : ¬ AP X) (size : 10 ≤ h)
    (lo : h ≤ X.card) (up : X.card ≤ 299) :
    low h ≤ (privateSet X).card ∧
    (¬ LargeClose.Near h X → high h ≤ (privateSet X).card) := by
  obtain ⟨P,hp⟩ := exists_longest (card_pos.mp (by omega : 0 < X.card))
  have gap : P.card < X.card := by
    by_contra! h
    exact bad ((eq_of_subset_of_card_le hp.sub h) ▸ hp.ap)
  by_cases one : X.card = P.card+1
  · refine ⟨basic hp one size lo up,?_⟩
    intro miss
    rw [high,pair_eq]
    exact (min_le_left ..).trans (LargeLabel.individual_sharp hp one (by omega) lo miss)
  have paid := full hp (by omega) size lo up
  exact ⟨(min_le_left ..).trans paid,fun _ => paid⟩

end
end Conjectures.Erdos272.Middle.LargeHeightAnyExact
