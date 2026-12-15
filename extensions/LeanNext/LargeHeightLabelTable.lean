module

public import LeanNext.LargeHeightLabelPrice
public import LeanNext.LargeHeightPrimeFast

/-!
Proposition lg:high, paper/tex/large.tex. The primitive-pair rate can
be substituted in the two-grid inequality. Store only the eight
increments and the final surcharge. All stored integers are proved
equal to their defining formulas.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightLabelTable
open Finset WorstPoint ReserveGrid
open LargeHeightLabelPrice (high correction surcharge delta)
open StarIntervalTable (scan scan_block)
open LargeHeightPrimeShort (demand)
open LargeHeightLinear (needed)
open LargeHeightPrimeTest (passes)
open LargeHeightAnySharp (expense oriented)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {c x : ℤ} {W Y : Block} {n h k t E : ℕ}

def packed : ℕ → ℕ
  | 17 => 0x180603c0f
  | 18 => 0x300c030180a03c10
  | 19 => 0x300c030180a03c17
  | 20 => 0xc0300c060180a05414
  | 21 => 0xc0300c060180a0541c
  | 22 => 0x300c0300c060280f0541a
  | 23 => 0x300c03018060280f07019
  | 24 => 0x600c03018060280f07021
  | 25 => 0x600c03018060280f0702b
  | 26 => 0x900c060180a028150901f
  | 27 => 0x900c060180a03c1509025
  | 28 => 0xc00c060180a03c150902f
  | 29 => 0xc018060180a03c150b42f
  | 30 => 0xf018060280a03c1c0b42f
  | 31 => 0xf018060280a03c1c0b43c
  | 32 => 0x15018060280f0541c0dc30
  | 33 => 0x15018060280f0541c0dc3e
  | 34 => 0x180180a0280f054240dc3f
  | 35 => 0x1b0180a0280f0542410840
  | 36 => 0x1e0180a0280f054241084e
  | 37 => 0x1e0180a03c0f0702410852
  | _ => 0

def get (h i : ℕ) := (packed h / 1024^i)%1024

def valid (h : ℕ) :=
  decide (get h 8 = surcharge h) &&
    scan (fun i => decide (get h i = delta h (1+i))) 8

set_option maxHeartbeats 5000000 in
private theorem data : scan (fun i => valid (17+i)) 21 = true := by decide +kernel

def rebate (n h : ℕ) :=
  ADFinal.total (fun i => if get h (i-1) = 0 then 0
    else LargeHeightGapRate.budget n h (i+1)*get h (i-1)) 8 +
      LargeHeightCap.nearCount n h * get h 8

theorem rebate_eq (n : ℕ) (size : 17 ≤ h) (limit : h ≤ 37) :
    rebate n h = correction n h := by
  have ok := scan_block (f := valid) (start := 17) (len := 21) (i := h)
    data size (by omega)
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [rebate,correction,ok.1,ADFinal.total_eq,ADFinal.total_eq]
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨lb,ub⟩ := mem_Icc.mp hi
  have val : get h (i-1) = delta h (1+(i-1)) :=
    of_decide_eq_true (StarIntervalTable.scan_sound ok.2 (show i-1 < 8 by omega))
  rw [val,show 1+(i-1) = i by omega]
  split
  next zero => rw [zero,mul_zero]
  rfl

def target (n h k E : ℕ) :=
  let ordinary := demand n h k - capacity k ((n-1)/2)/4 - needed n h E
  max 1 (min (high h/7) ((HighTariff.w0 ordinary-3)/8))

def test (n h k E t : ℕ) : Bool :=
  let q := high h
  let u := rebate n h
  let s := 7*t
  decide (s ≤ q) &&
    (passes n h k E (min (LargeHeightLookup.basic k) s) 0 q u t ||
      (decide (10 ≤ k) && passes n h k E (min (LargeHeightLookup.price k) s)
        (LargeHeightLookup.rebate n k) q u t))

theorem checked (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hm : 17 ≤ W.card) (ht : W.card ≤ 37)
    (hk : 4 ≤ k) (room : 2*k ≤ n) (height : k ≤ Y.card)
    (bill : HighAvoid.Charge F n c E) (pass : test n W.card k E t = true) :
    F.card ≤ szabo n := by
  have miss := LargeHeightLabelPrice.avoid_sum w hu hm ht
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,rebate_eq n hm ht,
    LargeHeightLookup.basic_eq,LargeHeightLookup.price_eq,LargeHeightLookup.rebate_eq] at pass
  rcases pass with ⟨hs,left|⟨small,right⟩⟩
  · have root := LargeHeightRoot.simple w r hu height hk (min_le_left _ (7*t))
    exact LargeHeightPrimeTest.compare w r hk room height bill root miss (min_le_right _ _) hs left
  have root := LargeHeightRoot.graded w r hu height small (min_le_left _ (7*t))
  exact LargeHeightPrimeTest.compare w r hk room height bill root miss (min_le_right _ _) hs right

def floorHeight (n : ℕ) := max (LargeHeightShortTable.floorHeight n)
  (if n < 175 then 17 else if n < 200 then 18 else if n < 225 then 19
   else if n < 275 then 20 else 21)

def mark (n h : ℕ) :=
  if n < 114 then
    if 34 ≤ h then 4 else if 32 ≤ h then 6 else if 29 ≤ h then 7
    else if 27 ≤ h then 8 else if 21 ≤ h then 9 else 10
  else if n < 140 then
    if 37 ≤ h then 4 else if 36 ≤ h then 5 else if 33 ≤ h then 6
    else if 31 ≤ h then 7 else if 28 ≤ h then 8 else if 21 ≤ h then 9 else 10
  else if n < 160 then
    if 33 ≤ h then 4 else if 32 ≤ h then 5 else if 29 ≤ h then 6
    else if 27 ≤ h then 7 else if 24 ≤ h then 8 else if 18 ≤ h then 9 else 10
  else if n < 175 then
    if 31 ≤ h then 4 else if 30 ≤ h then 5 else if 27 ≤ h then 6
    else if 24 ≤ h then 7 else if 21 ≤ h then 8 else if 18 ≤ h then 9 else 10
  else if n < 200 then
    if 29 ≤ h then 4 else if 28 ≤ h then 5 else if 25 ≤ h then 6
    else if 22 ≤ h then 7 else if 19 ≤ h then 8 else 9
  else if n < 225 then
    if 27 ≤ h then 4 else if 26 ≤ h then 5 else if 23 ≤ h then 6
    else if 20 ≤ h then 7 else 9
  else if n < 250 then
    if 26 ≤ h then 4 else if 24 ≤ h then 5 else if 21 ≤ h then 6 else 8
  else if n < 275 then
    if 25 ≤ h then 4 else if 22 ≤ h then 5 else if 21 ≤ h then 7 else 10
  else
    if 23 ≤ h then 4 else if 22 ≤ h then 6 else 9

def trial (n h : ℕ) : Bool :=
  let k := mark n h
  let E := expense n h
  let t := target n h k E
  decide (LargeHeightPrimeTable.threshold n h ≤ k) ||
    (decide (4 ≤ k ∧ 2*k ≤ n) && (test n h k E t ||
      (test n h k E (t+1) || test n h k E (t-1))))

def row (n : ℕ) :=
  scan (fun i => trial n (floorHeight n+i)) (38-floorHeight n)

theorem cover (w : Witness F n c W) (hr : Right F c) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299)
    (size : 17 ≤ W.card) (limit : W.card ≤ 37) (cut : 4+(n-92)/12 < W.card)
    (enough : mark n W.card ≤ Y.card)
    (new : ¬ LargeHeightPrimeTable.threshold n W.card ≤ Y.card)
    (passed : trial n W.card = true) : F.card ≤ szabo n := by
  have bill := oriented w hr hn hu size cut
  simp only [trial,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at passed
  rcases passed with old|⟨⟨hk,room⟩,yes⟩
  · exact (new (old.trans enough)).elim
  rcases yes with mid|up|down
  · exact checked w r hu size limit hk room enough bill mid
  · exact checked w r hu size limit hk room enough bill up
  exact checked w r hu size limit hk room enough bill down

end
end Conjectures.Erdos272.Middle.LargeHeightLabelTable
