module

public import LeanNext.LargeHeightRoot

/-!
Proposition lg:high of paper/tex/large.tex. Cache the exact local
prices, since they depend only on the minimum size. Each row stores
the full and basic charges, eight increments and the last rebate,
using ten bits per field. The kernel checks every stored field.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightLookup
open Finset
open StarIntervalTable (scan scan_block)
open LargeHeightAnyExact (high low)
open LargeHeightAnyCost (credit delta surcharge)
open scoped BigOperators Classical
noncomputable section

variable {h k i : ℕ}

def baseCode : ℕ := 0x443a322e28221e1612100a0806020200000000
def data : ℕ → ℕ
  | 10 => 0x8080481c
  | 11 => 0x60581c
  | 12 => 0x4030180807830
  | 13 => 0x100e08834
  | 14 => 0x20280a0a03e
  | 15 => 0x6028100b84e
  | 16 => 0x406028170c85a
  | 17 => 0x2c150e85a
  | 18 => 0x10180a03c1411078
  | 19 => 0x140a03c1e12886
  | 20 => 0xc0a0541616090
  | 21 => 0x140a05420180a4
  | 22 => 0x20280f05426188b8
  | 23 => 0x240f070261b0c6
  | 24 => 0x18060280f070271f8e6
  | 25 => 0x180f07035218ec
  | 26 => 0xa028150902d23908
  | 27 => 0x603c15090342691c
  | 28 => 0xc0a03c150903f2993a
  | 29 => 0x3c150b4412c944
  | 30 => 0x30280a03c1c0b43b31970
  | 31 => 0x140a03c1c0b44f33984
  | 32 => 0xc060280f0541c0dc3c391aa
  | 33 => 0xc0f0541c0dc4a3d1b8
  | 34 => 0x40280f054240dc573e1dc
  | 35 => 0x240f0542410859421f4
  | 36 => 0x80280f054241086646a1c
  | 37 => 0x4070241087049a1c
  | 38 => 0x2c150702d1385d4e24c
  | 39 => 0x34150702d1386f52a72
  | 40 => 0x503c150702d1388256a9c
  | 41 => 0x4150702d16c885aaac
  | 42 => 0xe03c150903716c7661ae4
  | 43 => 0x603c150903716c9264b04
  | 44 => 0x240f0541c090371a47b6cb3a
  | 45 => 0x541c090371a49171b4c
  | 46 => 0x70541c090421a4a972378
  | 47 => 0x10541c0b4421e09f77b96
  | 48 => 0x2c0f0541c0b4421e0a4813da
  | 49 => 0x20541c0b4421e0c9837f0
  | 50 => 0x200b44e220c5837f5
  | 51 => 0x904e220ee837f5
  | 52 => 0x104e2210e837f5
  | 53 => 0x232652c837f5
  | 54 => 0x32654c837f5
  | 55 => 0x1a180837f5
  | 56 => 0x1658f837f5
  | 57 => 0xcdb5837f5
  | 58 => 0x7dc9837f5
  | 59 => 0x1e8837f5
  | 60 => 0x1e8837f5
  | 61 => 0x1e8837f5
  | 62 => 0x1e8837f5
  | 63 => 0x1e8837f5
  | 64 => 0x1e8837f5
  | 65 => 0x1e8837f5
  | 66 => 0x1e8837f5
  | 67 => 0x1e8837f5
  | 68 => 0x1e8837f5
  | 69 => 0x1e8837f5
  | 70 => 0x1e8837f5
  | 71 => 0x1e8837f5
  | 72 => 0x1e8837f5
  | 73 => 0x1e8837f5
  | 74 => 0x1e8837f5
  | 75 => 0x1e8837f5
  | 76 => 0x1e8837f5
  | 77 => 0x1e8837f5
  | 78 => 0x1e8837f5
  | 79 => 0x1e8837f5
  | 80 => 0x1e8837f5
  | _ => 0

def base (k : ℕ) := (baseCode / 256^k)%256
def get (h i : ℕ) := (data h / 1024^i)%1024

def stage (h i : ℕ) :=
  if 0 < i then min (get h 0)
    (max (get h 1) (UnequalHigh.pairCount (h-1)-LargeHeightGapRate.forbidden h (i+1)))
  else get h 1

def inc (h i : ℕ) :=
  decide (get h (i+1) = stage h i - stage h (i-1))

def valid (h : ℕ) :=
  decide (get h 0 = high h ∧ get h 1 = low h) &&
    (decide (get h 10 = get h 0 - stage h 8) && scan (fun j => inc h (1+j)) 8)

def small (k : ℕ) := decide (base k = LargeHeightRoot.basic k)

section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
private theorem a : scan (fun j => valid (10+j)) 15 = true := by decide +kernel
private theorem b : scan (fun j => valid (25+j)) 15 = true := by decide +kernel
private theorem c : scan (fun j => valid (40+j)) 15 = true := by decide +kernel
private theorem d : scan (fun j => valid (55+j)) 15 = true := by decide +kernel
private theorem e : scan (fun j => valid (70+j)) 11 = true := by decide +kernel
private theorem f : scan (fun j => small (4+j)) 15 = true := by decide +kernel
end

theorem stored (lo : 10 ≤ h) (hi : h ≤ 80) :
    get h 0 = high h ∧ get h 1 = low h ∧ get h 10 = surcharge h ∧
      ∀ i, 1 ≤ i → i ≤ 8 → get h (i+1) = delta h i := by
  have hit : valid h = true := by
    by_cases x : h < 25
    · exact scan_block (f := valid) (start := 10) (len := 15) a lo x
    by_cases y : h < 40
    · exact scan_block (f := valid) (start := 25) (len := 15) b (by omega) y
    by_cases z : h < 55
    · exact scan_block (f := valid) (start := 40) (len := 15) c (by omega) z
    by_cases w : h < 70
    · exact scan_block (f := valid) (start := 55) (len := 15) d (by omega) w
    exact scan_block (f := valid) (start := 70) (len := 11) e (by omega) (by omega)
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨⟨top,bottom⟩,last,rest⟩ := hit
  have level (i : ℕ) : stage h i = credit h i := by
    simp only [stage,credit,top,bottom]
  refine ⟨top,bottom,?_,?_⟩
  · rw [last,top,level,surcharge]
  intro i start finish
  have checked := scan_block (f := inc h) (start := 1) (len := 8)
    (i := i) rest start (by omega)
  simp only [inc,decide_eq_true_eq,level] at checked
  exact checked

def price (h : ℕ) :=
  if 10 ≤ h ∧ h ≤ 80 then get h 0 else high h

def basic (k : ℕ) :=
  if 4 ≤ k ∧ k ≤ 18 then base k else LargeHeightRoot.basic k

def rebate (n h : ℕ) :=
  if 10 ≤ h ∧ h ≤ 80 then
    ADFinal.total (fun i => if get h (i+1) = 0 then 0
       else LargeHeightGapRate.budget n h (i+1)*get h (i+1)) 8 +
      LargeHeightCap.nearCount n h * get h 10
  else LargeHeightAnyCost.correction n h

theorem price_eq (h : ℕ) : price h = high h := by
  rw [price]
  split
  next yes => exact (stored yes.1 yes.2).1
  rfl

theorem basic_eq (k : ℕ) : basic k = LargeHeightRoot.basic k := by
  rw [basic]
  split
  next yes =>
    have hit := scan_block (f := small) (start := 4) (len := 15) (i := k)
      f yes.1 (by omega)
    exact of_decide_eq_true hit
  rfl

theorem rebate_eq (n h : ℕ) :
    rebate n h = LargeHeightAnyCost.correction n h := by
  rw [rebate]
  split
  next yes =>
    obtain ⟨_,_,last,incr⟩ := stored yes.1 yes.2
    rw [last,LargeHeightAnyCost.correction,ADFinal.total_eq,ADFinal.total_eq]
    congr 1
    apply sum_congr rfl
    intro i hi
    obtain ⟨sl,su⟩ := mem_Icc.mp hi
    rw [incr i sl su]
    split
    next zero => rw [zero,mul_zero]
    rfl
  rfl

end
end Conjectures.Erdos272.Middle.LargeHeightLookup
