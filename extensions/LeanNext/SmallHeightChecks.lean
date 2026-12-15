module

public import LeanNext.SmallHeight

/-! One bound per board and second size. The tie maximum has at most
four terms here. All computations use exact natural arithmetic. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint HighAvoid
noncomputable section

variable {n k H j L t : ℕ} {F : Family} {c u : ℤ} {B Y : Block}

def pairs (m : ℕ) := m*(m-1)/2
def steps (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, m => (pairs (m-1) - pairs (m-1-b)) + steps b i (m-1)

theorem steps_eq (b i m : ℕ) : steps b i m = layers b i m := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih => simp only [steps,layers,ih,Nat.choose_two_right,pairs]

def tieMax (n k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (steps k (i+1) n + steps (k-(i+1)) (k-(i+1)) (n-(i+1))) (tieMax n k i)

theorem tie_le (hp : 1 ≤ j) (ht : j ≤ t) : twoLists n k j ≤ tieMax n k t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [tieMax,steps_eq,steps_eq]
    rcases eq_or_lt_of_le ht with eq | lt
    · subst j
      exact le_max_left ..
    exact (ih (by omega)).trans (le_max_right ..)

def sufficient (n k H : ℕ) : Bool :=
  let tied := tieMax n k (k-1)
  let off := pairs (n-1) - pairs (n-1-H) + steps (k-1) (k-1) (n-1)
  decide (1 + grid n k + max tied off ≤ pairs n + 1 + (n-1)/4)

theorem sufficient_sound (pass : sufficient n k H = true) : fits n k H := by
  have bound : 1 + grid n k + max (tieMax n k (k-1)) (strictPrice n k H) ≤ szabo n := by
    simp only [sufficient,decide_eq_true_eq,steps_eq,pairs] at pass
    simp only [strictPrice,szabo,base,Nat.choose_two_right]
    exact pass
  constructor
  · intro i pos small
    have h : twoLists n k i ≤ tieMax n k (k-1) := tie_le pos (by omega)
    omega
  intro _
  omega

def ceiling4 (n : ℕ) : ℕ :=
  if n < 164 then 4 else if n < 174 then 5 else if n < 186 then 6 else
  if n < 200 then 7 else if n < 212 then 8 else if n < 222 then 9 else
  if n < 232 then 10 else if n < 244 then 11 else if n < 255 then 12 else
  if n < 266 then 13 else if n < 278 then 14 else 15

def ceiling5 (n : ℕ) : ℕ :=
  if n < 245 then 5 else if n < 258 then 6 else if n < 268 then 7 else
  if n < 282 then 8 else if n < 292 then 9 else 10

def scan (f : ℕ → ℕ) (k L : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => sufficient (L+i) k (f (L+i)) && scan f k L i

theorem scan_ok {f : ℕ → ℕ} (pass : scan f k L t = true) (lo : L ≤ n) (hi : n < L+t) :
    fits n k (f n) := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [scan,Bool.and_eq_true] at pass
    by_cases he : n = L+t
    · subst n
      exact sufficient_sound pass.1
    exact ih pass.2 (by omega)

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000

theorem safe4a : scan ceiling4 4 152 48 = true := by decide +kernel
theorem safe4b : scan ceiling4 4 200 50 = true := by decide +kernel
theorem safe4c : scan ceiling4 4 250 50 = true := by decide +kernel
theorem safe5 : scan ceiling5 5 234 66 = true := by decide +kernel

end

theorem four (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card ≤ B.card)
    (eq : Y.card = 4) (lo : 152 ≤ n) (hi : n ≤ 299) (hh : B.card ≤ ceiling4 n) :
    F.card ≤ szabo n := by
  apply of_fits w r hk (by omega) hh
  rw [eq]
  by_cases ha : n < 200
  · exact scan_ok safe4a lo (by omega)
  by_cases hb : n < 250
  · exact scan_ok safe4b (by omega) (by omega)
  exact scan_ok safe4c (by omega) (by omega)

theorem five (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card ≤ B.card)
    (eq : Y.card = 5) (lo : 234 ≤ n) (hi : n ≤ 299) (hh : B.card ≤ ceiling5 n) :
    F.card ≤ szabo n := by
  apply of_fits w r hk (by omega) hh
  rw [eq]
  exact scan_ok safe5 lo (by omega)

end
end Conjectures.Erdos272.Middle.SmallHeight
