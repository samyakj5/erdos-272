module

public import LeanNext.SmallHeightChecks
public import LeanNext.SmallHeightWeight

/-! Small-height coverage on the finite boards. No test depends on the
locations of either point, the sizes of intersections, or box data. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint
noncomputable section

variable {n k h L t : ℕ} {F : Family} {c u : ℤ} {B Y : Block}

def start (k h : ℕ) : ℕ :=
  if k = 4 then
    if h = 6 then 166 else if h = 7 then 172 else if h = 8 then 174 else
    if h = 9 then 182 else if h = 10 then 186 else if h = 11 then 188 else
    if h = 12 then 195 else if h = 13 then 206 else if h = 14 then 218 else
    if h = 15 then 230 else 300
  else if k = 5 then
    if h = 6 then 230 else if h = 7 then 228 else if h = 8 then 228 else
    if h = 9 then 227 else if h = 10 then 228 else if h = 11 then 228 else
    if h = 12 then 230 else if h = 13 then 242 else if h = 14 then 250 else
    if h = 15 then 262 else 300
  else if k = 6 then
    if h = 8 then 296 else if h = 9 then 290 else if h = 10 then 284 else
    if h = 11 then 278 else if h = 12 then 272 else if h = 13 then 284 else
    if h = 14 then 294 else 300
  else 300

def quick (n k h : ℕ) := scalar n (h-5) (k-1-2) (n/(h-2))
  (regularCap n k + 4*(1 + (pairs (n-1) - pairs (n-1-h))))
  (secondPrice n (k-1)) (4*(pairs n + 1 + (n-1)/4)) (steps (k-1) (k-1) (n-1))

theorem quick_eq (n k h : ℕ) : quick n k h = weighted n k h := by
  simp only [quick,weighted,steps_eq,szabo,base,Nat.choose_two_right,pairs]

def band (n k : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => (decide (n < start k (j+6)) || quick n k (j+6)) && band n k j

def segment (k L : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => band (L+i) k 10 && segment k L i

theorem band_sound (pass : band n k t = true) (low : 6 ≤ h) (upper : h < t+6)
    (ok : start k h ≤ n) : weighted n k h = true := by
  induction t with
  | zero => omega
  | succ j ih =>
    simp only [band,Bool.and_eq_true] at pass
    by_cases he : h = j+6
    · subst h
      have entry := pass.1
      simp only [Bool.or_eq_true,decide_eq_true_eq,quick_eq] at entry
      exact entry.resolve_left (not_lt.mpr ok)
    exact ih pass.2 (by omega)

theorem segment_sound (pass : segment k L t = true) (lo : L ≤ n) (hi : n < L+t) :
    band n k 10 = true := by
  induction t with
  | zero => omega
  | succ j ih =>
    simp only [segment,Bool.and_eq_true] at pass
    by_cases he : n = L+j
    · subst n
      exact pass.1
    exact ih pass.2 (by omega)

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000

theorem w4a : segment 4 166 34 = true := by decide +kernel
theorem w4b : segment 4 200 25 = true := by decide +kernel
theorem w4c : segment 4 225 25 = true := by decide +kernel
theorem w4d : segment 4 250 25 = true := by decide +kernel
theorem w4e : segment 4 275 25 = true := by decide +kernel
theorem w5a : segment 5 227 23 = true := by decide +kernel
theorem w5b : segment 5 250 25 = true := by decide +kernel
theorem w5c : segment 5 275 25 = true := by decide +kernel
theorem w6 : segment 6 272 28 = true := by decide +kernel

end

set_option maxHeartbeats 4000000 in
theorem weighted_check (hk : 4 ≤ k) (top : k ≤ 6) (low : 6 ≤ h) (upper : h ≤ 15)
    (ok : start k h ≤ n) (hi : n ≤ 299) : weighted n k h = true := by
  refine band_sound (t := 10) ?_ low (by omega) ok
  rcases show k = 4 ∨ k = 5 ∨ k = 6 by omega with rfl | rfl | rfl
  · have hn : 166 ≤ n := (show 166 ≤ start 4 h by interval_cases h <;> decide).trans ok
    by_cases h1 : n < 200
    · exact segment_sound w4a hn (by omega)
    by_cases h2 : n < 225
    · exact segment_sound w4b (by omega) (by omega)
    by_cases h3 : n < 250
    · exact segment_sound w4c (by omega) (by omega)
    by_cases h4 : n < 275
    · exact segment_sound w4d (by omega) (by omega)
    exact segment_sound w4e (by omega) (by omega)
  · have hn : 227 ≤ n := (show 227 ≤ start 5 h by interval_cases h <;> decide).trans ok
    by_cases h1 : n < 250
    · exact segment_sound w5a hn (by omega)
    by_cases h2 : n < 275
    · exact segment_sound w5b (by omega) (by omega)
    exact segment_sound w5c (by omega) (by omega)
  have hn : 272 ≤ n := (show 272 ≤ start 6 h by interval_cases h <;> decide).trans ok
  exact segment_sound w6 hn (by omega)

def rangeOK (n k h : ℕ) : Prop :=
  (k = 4 ∧ 152 ≤ n ∧ h ≤ ceiling4 n) ∨
  (k = 5 ∧ 234 ≤ n ∧ h ≤ ceiling5 n) ∨
  (4 ≤ k ∧ k ≤ 6 ∧ k < h ∧ 6 ≤ h ∧ h ≤ 15 ∧ start k h ≤ n)

theorem result (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card ≤ B.card)
    (lo : 150 ≤ n) (hi : n ≤ 299) (ok : rangeOK n Y.card B.card) : F.card ≤ szabo n := by
  rcases ok with ⟨eq,hn,hh⟩ | ⟨eq,hn,hh⟩ | ⟨bot,top,lt,low,upper,pass⟩
  · exact four w r hk eq hn hi hh
  · exact five w r hk eq hn hi hh
  exact of_weighted w r lt (by omega) (by omega) low (by omega)
    (weighted_check bot top low upper pass hi)

end
end Conjectures.Erdos272.Middle.SmallHeight
