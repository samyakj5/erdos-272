module

public import LeanNext.LargeHeightShort

/-!
Proposition lg:high in paper/tex/large.tex, using the fixed-pair
allowance for short ordinary and nonordinary progressions. Choose the
supporting slope at the adjusted ordinary demand.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightShortTest
open Finset TriplePrice WorstPoint CoverGraph
open LargeHeightShort (demand allRows)
open LargeHeightLinear (needed)
open LargeHeightAnyExact (high)
open LargeHeightAnyCost (correction)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n k p e E q u s : ℕ} {W Y : Block} {c x : ℤ}

def slope (n h k E q : ℕ) := min q (HighTariff.w0 (demand n h k - needed n h E) - 3)

def passes (n h k E p e q u s : ℕ) : Bool :=
  decide (p*allRows n k+(s-p)*demand n h k+(q-s)*needed n h E+LargeHeightCap.triples (s+3) >
    LargeHeightCap.triples n+s*HighTariff.m0 (s+3)+1+e+p*(n-2)+u)

theorem compare (w : Witness F n c W) (r : Second F c x Y) (hk : 4 ≤ k)
    (height : k ≤ Y.card) (bill : HighAvoid.Charge F n c E)
    (root : LargeHeightRoot.Charge F n c p e)
    (miss : q*(avoidRows F c).card ≤ (∑ X ∈ avoidRows F c, (privateSet X).card)+u)
    (hp : p ≤ s) (hs : s ≤ q) (test : passes n W.card k E p e q u s = true) :
    F.card ≤ szabo n := by
  by_contra! bad
  obtain ⟨all,combined⟩ := LargeHeightShort.required w r hk height bad
  have minimum := (LargeHeightLinear.lower w r (hk.trans height) bad bill).2
  have first := Nat.mul_le_mul_left p all
  have second := Nat.mul_le_mul_left (s-p) combined
  have third := Nat.mul_le_mul_left (q-s) minimum
  have add := Nat.add_le_add (Nat.add_le_add first second) third
  have identity (a b d : ℕ) :
      p*(a+b+d)+(s-p)*(a+b)+(q-s)*b = s*a+q*b+p*d := by
    calc
      _ = (p+(s-p))*a + ((p+(s-p))+(q-s))*b + p*d := by ring
      _ = _ := by rw [Nat.add_sub_of_le hp,Nat.add_sub_of_le hs]
  rw [identity] at add
  have line := LargeHeightLine.line w.good w.inside s
  have union := LargeHeightDouble.together F c
  unfold LargeHeightRoot.Charge at root
  simp only [passes,LargeHeightCap.triples_eq,decide_eq_true_eq] at test
  omega

def test (n h k E : ℕ) : Bool :=
  let q := high h
  let u := correction n h
  let s := slope n h k E q
  passes n h k E (min (LargeHeightRoot.basic k) s) 0 q u s ||
    (decide (10 ≤ k) && passes n h k E (min (high k) s) (correction n k) q u s)

theorem checked (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hm : 10 ≤ W.card) (hk : 4 ≤ k) (height : k ≤ Y.card)
    (bill : HighAvoid.Charge F n c E) (pass : test n W.card k E = true) :
    F.card ≤ szabo n := by
  have miss := LargeHeightAnyCost.avoid_sum w hu hm
  let s := slope n W.card k E (high W.card)
  have hs : s ≤ high W.card := min_le_left _ _
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
  rcases pass with left|⟨small,right⟩
  · have root := LargeHeightRoot.simple w r hu height hk (min_le_left _ s)
    exact compare w r hk height bill root miss (min_le_right _ _) hs left
  have root := LargeHeightRoot.graded w r hu height small (min_le_left _ s)
  exact compare w r hk height bill root miss (min_le_right _ _) hs right

end
end Conjectures.Erdos272.Middle.LargeHeightShortTest
