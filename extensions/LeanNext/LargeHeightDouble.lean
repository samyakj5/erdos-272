module

public import LeanNext.LargeHeightRoot

/-!
Equations lg:required, lg:rates, lg:lines of paper/tex/large.tex.
Apply the supporting line simultaneously to the ordinary intervals,
the rooted crooked members, and the avoiding crooked members.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightDouble
open Finset TriplePrice WorstPoint CoverGraph
open LargeHeightRoot (rooted)
open LargeHeightLinear (demand needed slope)
open LargeHeightAnyExact (high)
open LargeHeightAnyCost (correction)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n h k p e E q u s : ℕ} {W Y : Block} {c x : ℤ}

def allRows (n : ℕ) :=
  UnequalHigh.pairCount (n-1)+n+(n-1)/4-LargeHeightCap.other n-3

theorem total (w : Witness F n c W) (r : Second F c x Y) (hk : 4 ≤ Y.card)
    (bad : szabo n < F.card) :
    allRows n ≤ (ordinary F).card+(avoidRows F c).card+(rooted F c).card := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have split := w.divide
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [eq] at split
  have room := LargeHeightCap.reg w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  rw [allRows,UnequalHigh.pair_eq]
  unfold rooted
  unfold szabo at bad
  omega

theorem together (F : Family) (c : ℤ) :
    (∑ X ∈ rooted F c, (privateSet X).card) +
    (∑ X ∈ avoidRows F c, (privateSet X).card) ≤ ∑ X ∈ F, (privateSet X).card := by
  have dis : Disjoint (rooted F c) (avoidRows F c) := by
    apply disjoint_left.mpr
    intro X hx hy
    exact (mem_avoids.mp hy).2 (mem_through.mp (mem_crooked.mp hx).1).2
  rw [← sum_union dis]
  apply sum_le_sum_of_subset
  exact union_subset (fun _ h => (mem_through.mp (mem_crooked.mp h).1).1)
    (fun _ h => (mem_crooked.mp (mem_avoids.mp h).1).1)

def passes (n h E p e q u s : ℕ) : Bool :=
  decide (p*allRows n+(s-p)*demand n h+(q-s)*needed n h E+LargeHeightCap.triples (s+3) >
    LargeHeightCap.triples n+s*HighTariff.m0 (s+3)+1+e+p*(n-2)+u)

theorem compare (w : Witness F n c W) (r : Second F c x Y) (hk : 4 ≤ Y.card)
    (bill : HighAvoid.Charge F n c E)
    (root : LargeHeightRoot.Charge F n c p e)
    (miss : q*(avoidRows F c).card ≤ (∑ X ∈ avoidRows F c, (privateSet X).card)+u)
    (hp : p ≤ s) (hs : s ≤ q) (test : passes n W.card E p e q u s = true) :
    F.card ≤ szabo n := by
  by_contra! bad
  have first := Nat.mul_le_mul_left p (total w r hk bad)
  obtain ⟨both,minimum⟩ := LargeHeightLinear.lower w r hk bad bill
  have second := Nat.mul_le_mul_left (s-p) both
  have third := Nat.mul_le_mul_left (q-s) minimum
  have add := Nat.add_le_add (Nat.add_le_add first second) third
  have identity (a b d : ℕ) :
      p*(a+b+d)+(s-p)*(a+b)+(q-s)*b = s*a+q*b+p*d := by
    calc
      _ = (p+(s-p))*a + ((p+(s-p))+(q-s))*b + p*d := by ring
      _ = _ := by rw [Nat.add_sub_of_le hp,Nat.add_sub_of_le hs]
  rw [identity] at add
  have line := LargeHeightLine.line w.good w.inside s
  have union := together F c
  unfold LargeHeightRoot.Charge at root
  simp only [passes,LargeHeightCap.triples_eq,decide_eq_true_eq] at test
  omega

def test (n h k E : ℕ) : Bool :=
  let q := high h
  let u := correction n h
  let s := slope n h E q
  passes n h E (min (LargeHeightRoot.basic k) s) 0 q u s ||
    (decide (10 ≤ k) && passes n h E (min (high k) s) (correction n k) q u s)

theorem checked (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hm : 10 ≤ W.card) (hk : 4 ≤ k) (height : k ≤ Y.card)
    (bill : HighAvoid.Charge F n c E) (pass : test n W.card k E = true) :
    F.card ≤ szabo n := by
  have miss := LargeHeightAnyCost.avoid_sum w hu hm
  let s := slope n W.card E (high W.card)
  have hs : s ≤ high W.card := min_le_left _ _
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
  rcases pass with left|⟨small,right⟩
  · have root := LargeHeightRoot.simple w r hu height hk (min_le_left _ s)
    exact compare w r (hk.trans height) bill root miss (min_le_right _ _) hs left
  have root := LargeHeightRoot.graded w r hu height small (min_le_left _ s)
  exact compare w r (hk.trans height) bill root miss (min_le_right _ _) hs right

end
end Conjectures.Erdos272.Middle.LargeHeightDouble
