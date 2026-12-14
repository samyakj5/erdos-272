module

public import Conjectures.Erdos272.GirthNumbers

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace Girth
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q V A U t : ℕ} {S T : Block} {G : Family} {a : ℤ}

set_option maxRecDepth 42000
set_option maxHeartbeats 26000000



def weight (n h : ℕ) := 1000*h*(h-2)/n

abbrev fair (n h v : ℕ) : Prop :=
  let b := weight n h
  let j := 1500 - b/2
  0 < b ∧ 500*b*regularCap n v + (j^2+2*22164)*n^2 + 2000*b*((n-1).choose 2+h) ≤
    2000*b*(szabo n+(n-1-h).choose 2)

def fairCheck (h v N : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => decide (fair (N+j) h v) && fairCheck h v N j

theorem fair_sound {v j : ℕ} (hc : fairCheck h v N j = true) (hn : N ≤ n) (hu : n < N+j) :
    fair n h v := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [fairCheck,Bool.and_eq_true] at hc
    by_cases he : n = N+j
    · subst n; exact of_decide_eq_true hc.1
    exact ih hc.2 (by omega)

abbrev few (n h u : ℕ) : Prop :=
  1670*n^2 + 4000*((n-1).choose 2 + h + u*n) ≤ 4000*(szabo n + (n-1-h).choose 2)

def fewCheck (h u N : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => decide (few (N+j) h u) && fewCheck h u N j

theorem few_sound {u j : ℕ} (hc : fewCheck h u N j = true) (hn : N ≤ n) (hu : n < N+j) :
    few n h u := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [fewCheck,Bool.and_eq_true] at hc
    by_cases he : n = N+j
    · subst n; exact of_decide_eq_true hc.1
    exact ih hc.2 (by omega)

theorem few34 : fewCheck 34 4 450 50 = true := by decide +kernel
theorem few28 : fewCheck 28 9 450 50 = true := by decide +kernel
theorem few21 : fewCheck 21 16 450 50 = true := by decide +kernel

variable {F : Family} {c u : ℤ} {Y B : Block} {v : ℕ}

theorem little (w : Witness F n c B) (r : Second F c u Y) (hn : 450 ≤ n) (hu : n ≤ 499)
    (hlt : Y.card < B.card) (htwo : 2 ≤ Y.card) (hh : B.card ≤ h)
    (hy : (Y.card-1)^2 ≤ v) (hv : few n h v) : F.card ≤ szabo n := by
  have h1 := w.regular450 hn hu
  have h2 := (r.small_away w hlt).trans (Nat.mul_le_mul_right n hy)
  have h3 := w.tiny_large (by omega)
  have h4 := PairRay.rooted w.good w.inside w.point w.misses
  have h5 := Nat.choose_le_choose 2 (show n-1-h ≤ n-1-B.card by omega)
  have h6 := w.divide
  unfold few at hv
  omega

theorem bridge (w : Witness F n c B) (hn : 450 ≤ n) (hu : n ≤ 499)
    (hh : 2 < B.card) (hh' : B.card ≤ 44) (hv : fair n B.card v)
    (hr : 4*(regular F).card+deficit n (ordinary F) ≤ regularCap n v) :
    F.card ≤ szabo n := by
  let b := weight n B.card
  let j := 1500 - b/2
  obtain ⟨a,l⟩ := w.data
  have ht := w.tiny_large hh
  have hs := PairRay.RankPrime.budget (by decide : 0 < 450) hn hu hh' fee450_44
  have hd := w.divide
  have hp := PairRay.rooted w.good w.inside w.point w.misses
  have hb : b*n ≤ 1000*B.card*(B.card-2) := Nat.div_mul_le_self _ _
  have hg := tangent_prime_root l (by omega) w.two (k:=j) (by unfold j;omega) hs hb
  have hj := Nat.mul_le_mul_right (deficit n (ordinary F))
    (show 1500000 ≤ 500*b + 1000*j by unfold j;omega)
  have h1 := Nat.mul_le_mul_left (500*b) hr
  have h2 := Nat.mul_le_mul_left (2000*b) hd
  have h3 := Nat.mul_le_mul_left (2000*b) hp
  have h4 := Nat.mul_le_mul_left (2000*b) ht
  have h5 : 500*b*regularCap n v + (j^2+2*22164)*n^2 + 2000*b*((n-1).choose 2+B.card) ≤
      2000*b*(szabo n+(n-1-B.card).choose 2) := hv.2
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2000) (show 0 < b from hv.1))
  linarith only [hg,hj,h1,h2,h3,h4,h5]

end Girth
end
end Conjectures.Erdos272


