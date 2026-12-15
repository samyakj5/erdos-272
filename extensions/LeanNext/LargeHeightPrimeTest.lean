module

public import LeanNext.LargeHeightPrimeShort

/-!
Section lg:coverage-bound and equation lg:lines in paper/tex/large.tex.
After accounting for the overlap, the same slope 7t pays both
ordinary and step-two progressions. The rooted and avoiding charges
are kept at separate rates.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightPrimeTest
open Finset TriplePrice WorstPoint CoverGraph
open LargeHeightPrimeShort (demand allRows)
open LargeHeightLinear (needed)
open LargeHeightAnyExact (high)
open LargeHeightAnyCost (correction)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n k p e E q u t : ℕ} {W Y : Block} {c x : ℤ}

def target (n h k E : ℕ) :=
  let ordinary := demand n h k - capacity k ((n-1)/2)/4 - needed n h E
  max 1 (min (high h/7) ((HighTariff.w0 ordinary-3)/8))

def passes (n h k E p e q u t : ℕ) : Bool :=
  let s := 7*t
  decide (8*(p*allRows n k+(s-p)*demand n h k+(q-s)*needed n h E) >
    8*LargeHeightCap.triples n+7*LargeHeightGrid.cap n (8*t)+
      8*LargeHeightGrid.cap ((n-1)/2+1) s+8*(e+p*(n-2)+u))

theorem compare (w : Witness F n c W) (r : Second F c x Y) (hk : 4 ≤ k)
    (room : 2*k ≤ n) (height : k ≤ Y.card) (bill : HighAvoid.Charge F n c E)
    (root : LargeHeightRoot.Charge F n c p e)
    (miss : q*(avoidRows F c).card ≤ (∑ X ∈ avoidRows F c, (privateSet X).card)+u)
    (hp : p ≤ 7*t) (hs : 7*t ≤ q)
    (test : passes n W.card k E p e q u t = true) : F.card ≤ szabo n := by
  by_contra! bad
  obtain ⟨all,combined⟩ := LargeHeightPrimeShort.required w r hk room height bad
  have minimum := (LargeHeightLinear.lower w r (hk.trans height) bad bill).2
  have first := Nat.mul_le_mul_left p all
  have second := Nat.mul_le_mul_left (7*t-p) combined
  have third := Nat.mul_le_mul_left (q-7*t) minimum
  have add := Nat.add_le_add (Nat.add_le_add first second) third
  have identity (a b d : ℕ) :
      p*(a+b+d)+(7*t-p)*(a+b)+(q-7*t)*b = 7*t*a+q*b+p*d := by
    calc
      _ = (p+(7*t-p))*a + ((p+(7*t-p))+(q-7*t))*b + p*d := by ring
      _ = _ := by rw [Nat.add_sub_of_le hp,Nat.add_sub_of_le hs]
  rw [identity] at add
  have line := LargeHeightPrime.pack w.good w.inside (by omega)
    (show longProgressions F k 2 ⊆ byStep (regular F) 2 from filter_subset ..) t
  have union := LargeHeightDouble.together F c
  unfold LargeHeightPrimeShort.cells at add
  unfold LargeHeightRoot.Charge at root
  simp only [passes,LargeHeightCap.triples_eq,decide_eq_true_eq] at test
  omega

def test (n h k E t : ℕ) : Bool :=
  let q := high h
  let u := correction n h
  let s := 7*t
  decide (s ≤ q) && (passes n h k E (min (LargeHeightRoot.basic k) s) 0 q u t ||
    (decide (10 ≤ k) && passes n h k E (min (high k) s) (correction n k) q u t))

theorem checked (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hm : 10 ≤ W.card) (hk : 4 ≤ k) (room : 2*k ≤ n) (height : k ≤ Y.card)
    (bill : HighAvoid.Charge F n c E) (pass : test n W.card k E t = true) :
    F.card ≤ szabo n := by
  have miss := LargeHeightAnyCost.avoid_sum w hu hm
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
  rcases pass with ⟨hs,left|⟨small,right⟩⟩
  · have root := LargeHeightRoot.simple w r hu height hk (min_le_left _ (7*t))
    exact compare w r hk room height bill root miss (min_le_right _ _) hs left
  have root := LargeHeightRoot.graded w r hu height small (min_le_left _ (7*t))
  exact compare w r hk room height bill root miss (min_le_right _ _) hs right

end
end Conjectures.Erdos272.Middle.LargeHeightPrimeTest
