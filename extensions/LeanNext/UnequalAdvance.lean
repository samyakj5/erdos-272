module

public import LeanNext.UnequalAdaptive
public import LeanNext.AdaptiveBase

/-! paper/tex/pairs.tex, Proposition prop:pairs-long. Seven simultaneous
step estimates at a common pivot. At each stage a counterexample must
have a later ordinary start and a shorter left extent relative to that
start. The first stage also handles the short initial list separately.
Every comparison is between explicit integers. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UnequalAdvance
open Finset WorstPoint CoverGraph UnequalAdaptive
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B Y H K : Block} {n d p b j h k i : ℕ} {c u : ℤ}

def start : ℕ → ℕ
  | 1 => 16
  | 2 => 35
  | 3 => 50
  | 4 => 57
  | 5 => 62
  | 6 => 66
  | 7 => 69
  | _ => 71

def gap (n : ℕ) : ℕ → ℕ
  | 1 => UnequalSmallStart.gap n
  | 2 => 20
  | 3 => 8
  | 7 => 4
  | 8 => 10
  | _ => 0

def extra : ℕ → ℕ
  | 4 => 200
  | 5 => 450
  | 6 => 730
  | 7 => 1250
  | _ => 0

def rate (n k : ℕ) := UnequalSlope.allowance n + extra k +
  if k = 7 ∧ n < 270 then 55 else 0

def compare (n k h : ℕ) :=
  if h ≤ n/2+1 then stage n h k (rate n k) (k+1) (start (k+1)) (gap n (k+1))
  else true

def heights (n k : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => compare n k (UnequalGap.floorHeight n+i) && heights n k i

def atSize (n k : ℕ) :=
  decide (budget n k (gap n k) (start k) ≤ rate n k) &&
  heights n k 32

def sweep (k a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => atSize (a+i) k && sweep k a i

def initial (a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => decide (budget (a+i) 1 7 12 ≤ rate (a+i) 1) && initial a i

theorem sweep_sound {a : ℕ} (test : sweep k a j = true) (lo : a ≤ n) (hi : n < a+j) :
    atSize n k = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [sweep,Bool.and_eq_true] at test
    rcases eq_or_lt_of_le (show n ≤ a+j by omega) with e|e
    · subst n
      exact test.1
    exact ih test.2 e

theorem initial_sound {a : ℕ} (test : initial a j = true) (lo : a ≤ n) (hi : n < a+j) :
    budget n 1 7 12 ≤ rate n 1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [initial,Bool.and_eq_true] at test
    rcases eq_or_lt_of_le (show n ≤ a+j by omega) with e|e
    · subst n
      exact of_decide_eq_true test.1
    exact ih test.2 e

theorem heights_sound (test : heights n k i = true) (lo : UnequalGap.floorHeight n ≤ h)
    (hi : h < UnequalGap.floorHeight n+i) : compare n k h = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    simp only [heights,Bool.and_eq_true] at test
    rcases eq_or_lt_of_le (show h ≤ UnequalGap.floorHeight n+i by omega) with e|e
    · subst h
      exact test.1
    exact ih test.2 e

structure Range (a : ℕ) : Prop where
  seed : initial a 5 = true
  s1 : sweep 1 a 5 = true
  s2 : sweep 2 a 5 = true
  s3 : sweep 3 a 5 = true
  s4 : sweep 4 a 5 = true
  s5 : sweep 5 a 5 = true
  s6 : sweep 6 a 5 = true
  s7 : sweep 7 a 5 = true

section
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem last_fee : ∀ i ∈ range 10,
    budget (260+i) 7 (gap (260+i) 7) (start 7) ≤ rate (260+i) 7 := by decide +kernel

theorem last_steps : ∀ i ∈ range 10, heights (260+i) 7 32 = true := by decide +kernel

theorem test260 : Range 260 := by constructor <;> decide +kernel
theorem test265 : Range 265 := by constructor <;> decide +kernel
theorem test270 : Range 270 := by constructor <;> decide +kernel
theorem test275 : Range 275 := by constructor <;> decide +kernel
theorem test280 : Range 280 := by constructor <;> decide +kernel
theorem test285 : Range 285 := by constructor <;> decide +kernel
theorem test290 : Range 290 := by constructor <;> decide +kernel
theorem test295 : Range 295 := by constructor <;> decide +kernel

end

theorem locate (hn : 260 ≤ n) (hu : n ≤ 299) : ∃ a, Range a ∧ a ≤ n ∧ n < a+5 := by
  by_cases h1 : n < 265
  · exact ⟨260,test260,hn,h1⟩
  by_cases h2 : n < 270
  · exact ⟨265,test265,by omega,h2⟩
  by_cases h3 : n < 275
  · exact ⟨270,test270,by omega,h3⟩
  by_cases h4 : n < 280
  · exact ⟨275,test275,by omega,h4⟩
  by_cases h5 : n < 285
  · exact ⟨280,test280,by omega,h5⟩
  by_cases h6 : n < 290
  · exact ⟨285,test285,by omega,h6⟩
  by_cases h7 : n < 295
  · exact ⟨290,test290,by omega,h7⟩
  exact ⟨295,test295,by omega,by omega⟩

theorem usable (hn : 260 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*h) (cap : h ≤ 1+n/2)
    (hk : 1 ≤ k) (hk' : k ≤ 7) :
    budget n k (gap n k) (start k) ≤ rate n k ∧
      stage n h k (rate n k) (k+1) (start (k+1)) (gap n (k+1)) = true := by
  obtain ⟨a,ok,lo,hi⟩ := locate hn hu
  have scan : sweep k a 5 = true := by
    interval_cases k
    · exact ok.s1
    · exact ok.s2
    · exact ok.s3
    · exact ok.s4
    · exact ok.s5
    · exact ok.s6
    · exact ok.s7
  have hs := sweep_sound scan lo hi
  rw [atSize,Bool.and_eq_true] at hs
  have ht := heights_sound (h := h) hs.2 (by unfold UnequalGap.floorHeight; omega)
    (by unfold UnequalGap.floorHeight; omega)
  rw [compare,ite_eq_left (show h ≤ n/2+1 by omega)] at ht
  exact ⟨of_decide_eq_true hs.1,ht⟩

/-- Any surviving ordinary list must start far from c compared to
the space available on the other side of c. -/
theorem restrict (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) (big : szabo n < F.card) :
    71 < p ∧ 8*(c-1).toNat < p+10 := by
  have cap := HeightConclusion.height w big
  obtain ⟨far,farther,base⟩ := AdaptiveBase.bound w f r hk hn hu tall big
  have hn' : 220 ≤ n := by omega
  have second : start 2 < p ∧ 2*(c-1).toNat < p + gap n 2 := by
    obtain ⟨cost,test⟩ := usable hn hu tall cap (show 1 ≤ 1 by decide) (by decide)
    rcases farther with large|near
    · exact advance w f r hk hn' hu tall (by decide : 0 < 1) (by decide : 1 ≤ 16)
        large (show 1*(c-1).toNat < p+gap n 1 by rw [one_mul]; exact base)
        cost (by decide : 0 < 2) test big
    obtain ⟨a,ok,lo,hi⟩ := locate hn hu
    have cost' := initial_sound ok.seed lo hi
    exact advance w f r hk hn' hu tall (by decide : 0 < 1) (by decide : 1 ≤ 12)
      far (show 1*(c-1).toNat < p+7 by omega) cost' (by decide : 0 < 2) test big
  have step (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 7)
      (prev : start j < p ∧ j*(c-1).toNat < p+gap n j) :
      start (j+1) < p ∧ (j+1)*(c-1).toNat < p+gap n (j+1) := by
    obtain ⟨cost,test⟩ := usable hn hu tall cap (k := j) (by omega) hi
    have pos : 1 ≤ start j := by interval_cases j <;> decide
    exact advance w f r hk hn' hu tall (by omega) pos prev.1 prev.2 cost (by omega) test big
  have third := step 2 (by decide) (by decide) second
  have fourth := step 3 (by decide) (by decide) third
  have fifth := step 4 (by decide) (by decide) fourth
  have sixth := step 5 (by decide) (by decide) fifth
  have seventh := step 6 (by decide) (by decide) sixth
  exact step 7 (by decide) (by decide) seventh

theorem right_edge (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card)
    (right : ReserveGrid.Right F c) (big : szabo n < F.card) :
    9*(c-1) + B.card < (n:ℤ)+10 := by
  by_cases ne : (avoids (ordinary F) c).Nonempty
  · obtain ⟨H,K,p,b,f⟩ := UnequalOpenings.choose w ne (UnequalCentre.ordinary_right right)
    have pos := restrict w f r hk hn hu tall big
    have room := f.room w
    omega
  exact (big.not_ge (UnequalCentre.no_ordinary w r hk (by omega) hu tall ne)).elim

/-- All positions except two explicit end intervals of the board. -/
theorem bound (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card)
    (left : (n:ℤ)+10 ≤ 9*(c-1)+B.card)
    (right : (n:ℤ)+10 ≤ 9*((n:ℤ)-c)+B.card) : F.card ≤ szabo n := by
  by_contra! big
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact left.not_gt (right_edge w r hk hn hu tall h big)
  have h' := right_edge (UnequalCentre.reverse_witness w) (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using tall) h (by simpa using big)
  rw [reflected_card,mirror] at h'
  omega

/-- In particular this includes the middle six sevenths of the board. -/
theorem middle (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card)
    (left : (n:ℤ) ≤ 14*(c-1)) (right : (n:ℤ) ≤ 14*((n:ℤ)-c)) :
    F.card ≤ szabo n :=
  bound w r hk hn hu tall (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.UnequalAdvance
