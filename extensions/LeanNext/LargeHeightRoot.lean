module

public import LeanNext.LargeHeightAnyCost
public import LeanNext.LargeHeightLinear

/-!
The two rates in equation lg:rates and the fixed-pair deduction
of paper/tex/large.tex. Below the second minimum every rooted member
also contains the second point. Charge only the remaining crooked
members, either at the denominator rate or at the graded rate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightRoot
open Finset TriplePrice WorstPoint CoverGraph
open LargeHeightRate (evaluate evaluate_eq charged)
open LargeHeightAnyExact (high least member)
open LargeHeightAnyCost (correction)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n k h p e : ℕ} {X W Y : Block} {c x : ℤ}

abbrev rooted (F : Family) (c : ℤ) := crooked (through F c)

def Charge (F : Family) (n : ℕ) (c : ℤ) (p e : ℕ) : Prop :=
  p*(rooted F c).card ≤ (∑ X ∈ rooted F c, (privateSet X).card) + e + p*(n-2)

def rate (m : ℕ) :=
  min (LargeHeightAnyExact.single m)
      (evaluate m 2 ((2*m+2)/3) (m-(2*m+2)/3))

def basic (k : ℕ) :=
  min (LargeHeightRate.low 50) (least rate k (49-k))

theorem lower (bad : ¬ AP X) (small : 4 ≤ k) (lo : k ≤ X.card) (up : X.card ≤ 299) :
    basic k ≤ (privateSet X).card := by
  rw [basic]
  by_cases big : 50 ≤ X.card
  · have bound := LargeHeightCap.local_estimate bad (by decide : 30 ≤ 50) big up
    have := LargeHeightRate.ordered 50
    split at bound <;> omega
  have ok := member (i := 49-k) rate lo (by omega)
  refine (min_le_right ..).trans (ok.trans ?_)
  rw [rate,LargeHeightAnyExact.single,
    evaluate_eq (a := (X.card+2)/2) _ _ (by omega) (by omega),
    evaluate_eq (a := (2*X.card+2)/3) _ _ (by omega) (by omega)]
  obtain ⟨P,hp⟩ := exists_longest (card_pos.mp (by omega : 0 < X.card))
  have gap : P.card < X.card := by
    by_contra! h
    exact bad ((eq_of_subset_of_card_le hp.sub h) ▸ hp.ap)
  by_cases one : X.card = P.card+1
  · exact (min_le_left ..).trans
      (charged hp (by omega) (by omega) (by omega) (.inr (by omega)))
  exact (min_le_right ..).trans
    (charged hp (by omega) (by omega) (by omega) (.inl (by omega)))

theorem short (w : Witness F n c W) (r : Second F c x Y) (height : k ≤ Y.card) :
    ((rooted F c).filter (fun X => ¬ k ≤ X.card)).card ≤ n-2 := by
  let G := (rooted F c).filter (fun X => ¬ k ≤ X.card)
  have sub : G ⊆ F := fun _ h => (mem_through.mp (mem_crooked.mp (mem_filter.mp h).1).1).1
  have both (X : Block) (hx : X ∈ G) : c ∈ X ∧ x ∈ X := by
    have := (mem_filter.mp hx).2
    exact WitnessSplit.short_points w r (sub hx) (by omega)
  by_cases ne : G.Nonempty
  · have count := PairRay.fixed_pair (w.good.sub sub) (w.inside.sub sub)
      (fun {_} h => (both _ h).1) (fun {_} h => (both _ h).2) r.diff
      (fun _ h => (mem_crooked.mp (mem_filter.mp h).1).2) ne
    change G.card ≤ n-2
    omega
  change G.card ≤ n-2
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

theorem lift (w : Witness F n c W) (r : Second F c x Y) (height : k ≤ Y.card)
    (price : ∀ G : Family, Good G → Inside n G → (∀ X ∈ G, ¬ AP X) →
      (∀ X ∈ G, k ≤ X.card) → p*G.card ≤ (∑ X ∈ G, (privateSet X).card) + e) :
    Charge F n c p e := by
  let G := (rooted F c).filter (fun X => k ≤ X.card)
  have sub : G ⊆ F := fun _ h => (mem_through.mp (mem_crooked.mp (mem_filter.mp h).1).1).1
  have good := price G (w.good.sub sub) (w.inside.sub sub)
    (fun _ h => (mem_crooked.mp (mem_filter.mp h).1).2) (fun _ h => (mem_filter.mp h).2)
  have upper : (rooted F c).card ≤ G.card+(n-2) := by
    have split : G.card+((rooted F c).filter (fun X => ¬ k ≤ X.card)).card =
        (rooted F c).card := card_filter_add_card_filter_not (fun X : Block => k ≤ X.card)
    have few := short w r height
    omega
  have bound := Nat.mul_le_mul_left p upper
  rw [Nat.mul_add] at bound
  have large : (∑ X ∈ G, (privateSet X).card) ≤
      ∑ X ∈ rooted F c, (privateSet X).card := sum_le_sum_of_subset (filter_subset ..)
  unfold Charge
  omega

theorem simple (w : Witness F n c W) (r : Second F c x Y) (hu : n ≤ 299)
    (height : k ≤ Y.card) (hk : 4 ≤ k) (hp : p ≤ basic k) :
    Charge F n c p 0 := by
  apply lift w r height
  intro G _ hb bad small
  have single (X : Block) (hx : X ∈ G) : p ≤ (privateSet X).card := by
    have big := card_le_card (hb hx)
    rw [card_board] at big
    exact hp.trans (lower (bad X hx) hk (small X hx) (big.trans hu))
  have result := sum_le_sum single
  rw [sum_const,smul_eq_mul,mul_comm] at result
  exact result.trans (Nat.le_add_right ..)

theorem graded (w : Witness F n c W) (r : Second F c x Y) (hu : n ≤ 299)
    (height : k ≤ Y.card) (hk : 10 ≤ k) (hp : p ≤ high k) :
    Charge F n c p (correction n k) := by
  apply lift w r height
  intro G hf hb bad small
  exact (Nat.mul_le_mul_right _ hp).trans (LargeHeightAnyCost.family hf hb hu hk bad small)

end
end Conjectures.Erdos272.Middle.LargeHeightRoot
