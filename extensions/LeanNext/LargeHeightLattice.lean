module

public import LeanNext.LargeHeightRate
public import LeanNext.StarIntervalTable

/-!
A direct two-label improvement for Proposition lg:high of
paper/tex/large.tex. The distance indices of an exterior label on
the core lattice form an interval of positive integers. The primitive
pairs of every such interval give at least one quarter of the
squared length, verified from the checked coprime plane. Three or
more omissions use the denominator deficit with a separate cut
at exactly three omissions.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightLattice
open Finset TriplePrice ReserveGrid
open LargeHeightRate (charged evaluate evaluate_eq)
open StarIntervalTable (scan scan_sound scan_block fastSame fastRect)
open scoped Classical BigOperators
noncomputable section

variable {X P : Block} {m u x : ℕ}

def piece (u : ℕ) := max (if 16 ≤ u then 72 else 60) ((u*u+3)/4)

def row (u : ℕ) :=
  scan (fun x => decide (piece u ≤ fastSame x u)) (299-u)

def rows (a t : ℕ) := scan (fun i => row (a+i)) t

section
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000
private theorem first : rows 15 8 = true := by decide +kernel
private theorem second : rows 23 8 = true := by decide +kernel
private theorem third : rows 31 8 = true := by decide +kernel
private theorem fourth : rows 39 9 = true := by decide +kernel
end

theorem lower (size : 15 ≤ u) (top : u ≤ 47) (space : x+u ≤ 298) :
    piece u ≤ StarInterval.same x u := by
  have ok : row u = true := by
    by_cases h : u < 23
    · exact scan_block (f := row) (start := 15) (len := 8) first size h
    by_cases h' : u < 31
    · exact scan_block (f := row) (start := 23) (len := 8) second (by omega) h'
    by_cases h'' : u < 39
    · exact scan_block (f := row) (start := 31) (len := 8) third (by omega) h''
    exact scan_block (f := row) (start := 39) (len := 9) fourth (by omega) (by omega)
  unfold row at ok
  have entry : piece u ≤ fastSame x u :=
    of_decide_eq_true (scan_sound ok (show x < 299-u by omega))
  have a : x ≤ 574 := by omega
  have b : x+u ≤ 574 := by omega
  rw [fastSame,fastRect,Plane.verified Plane.checked b b,Plane.verified Plane.checked a a,
    Plane.verified Plane.checked a b,Plane.verified Plane.checked b a] at entry
  exact entry

def rate (m : ℕ) :=
  min 1013 (if m ≤ 17 then 106 else if m = 18 then 144 else (m-2)*(m-2)/2)

theorem mono {h : ℕ} (lo : h ≤ m) : rate h ≤ rate m := by
  have ge := Nat.mul_le_mul (show h-2 ≤ m-2 by omega) (show h-2 ≤ m-2 by omega)
  unfold rate
  have large : m ≤ 18 ∨ 17*17 ≤ (m-2)*(m-2) := by
    by_cases hm : m ≤ 18
    · exact .inl hm
    exact .inr (Nat.mul_le_mul (by omega) (by omega))
  split_ifs <;> omega

def test (m : ℕ) : Bool :=
  let a := (m+4)/2
  let b := (2*m+2)/3
  decide (rate m ≤ evaluate m 3 a (m-a)) &&
    decide (rate m ≤ evaluate m 4 b (m-b)) &&
    decide (rate m ≤ 2*piece (m-2)) &&
    decide (piece (m-2)+3*(m-2) ≤ UnequalHigh.pairCount (m-2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem checks : scan (fun i => test (17+i)) 33 = true := by decide +kernel

theorem checked (size : 17 ≤ m) (top : m ≤ 49) :
    (rate m ≤ LargeHeightRate.value m 3 ((m+4)/2) ∧
      rate m ≤ LargeHeightRate.value m 4 ((2*m+2)/3)) ∧
    rate m ≤ 2*piece (m-2) ∧ piece (m-2)+3*(m-2) ≤ (m-2).choose 2 := by
  have ok : test m = true :=
    scan_block (f := test) (start := 17) (len := 33) checks size (by omega)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [evaluate_eq (a := (m+4)/2) _ _ (by omega) (by omega),
    evaluate_eq (a := (2*m+2)/3) _ _ (by omega) (by omega),UnequalHigh.pair_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

theorem far (hp : Longest X P) (more : P.card+2 ≤ X.card)
    (size : 50 ≤ X.card) (up : X.card ≤ 299) : 1013 ≤ (privateSet X).card :=
  LargeHeightRate.more hp more (by decide : 30 ≤ 50) size up

theorem three (hp : Longest X P) (gap : P.card+3 ≤ X.card)
    (size : 17 ≤ X.card) (up : X.card ≤ 299) : rate X.card ≤ (privateSet X).card := by
  by_cases big : 50 ≤ X.card
  · exact (min_le_left ..).trans (far hp (by omega) big up)
  have ok := (checked size (by omega)).1
  by_cases eq : X.card = P.card+3
  · exact ok.1.trans (charged hp gap (by omega) (by omega) (.inr (by omega)))
  exact ok.2.trans (charged hp (by omega) (by omega) (by omega) (.inl (by omega)))

end
end Conjectures.Erdos272.Middle.LargeHeightLattice
