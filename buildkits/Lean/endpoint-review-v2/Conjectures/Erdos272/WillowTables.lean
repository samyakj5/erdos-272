module

public import Conjectures.Erdos272.HazelDense
public import Conjectures.Erdos272.WillowList
public import Conjectures.Erdos272.AcornBridge
public import Conjectures.Erdos272.WillowRegular

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace Willow
open Oak
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q : ℕ} {S T : Block} {G A : Family} {a : ℤ}

set_option maxRecDepth 42000
set_option maxHeartbeats 96000000

def early369 : List Slab :=
  [⟨1105,9,39,2780,1510,2350,110,8854⟩,
   ⟨1109,9,39,2760,1549,2336,120,8850⟩,
   ⟨1112,9,39,2760,1565,2336,120,8847⟩,
   ⟨1120,9,40,2910,1538,2447,45,8839⟩]

theorem early369_checked : heavySlabs 822 1120 plus 1 369 26335 1100 early369 = true := by decide +kernel

def first369 : List Slab :=
  [⟨1139,9,40,2744,1736,2326,128,8820⟩,
   ⟨1179,8,41,2712,1957,2304,144,8780⟩,
   ⟨1200,8,42,2960,1991,2488,20,8759⟩]

theorem first369_checked : heavySlabs 822 1200 plus 1 369 26999 1120 first369 = true := by decide +kernel

def nextH369 : List Slab :=
  [⟨1264,8,43,2726,2434,2316,137,8695⟩,
   ⟨1358,8,45,2680,3008,2285,160,8601⟩,
   ⟨1400,7,49,3000,3654,2523,0,8559⟩]

theorem nextH369_checked : heavySlabs 822 1400 plus 1 369 28194 1200 nextH369 = true := by decide +kernel

def plain369 : List Slab :=
  [⟨1421,7,50,2654,4346,2317,173,8538⟩,
   ⟨1459,7,51,2622,4625,2296,189,8500⟩,
   ⟨1521,6,52,2642,4944,2309,179,8438⟩,
   ⟨1637,6,55,2586,5779,2273,207,8322⟩,
   ⟨1819,6,59,2542,7116,2246,229,8140⟩,
   ⟨2144,5,66,2430,9575,2181,285,7815⟩,
   ⟨2701,4,78,2282,14441,2105,359,7258⟩,
   ⟨3999,3,98,0,26469,1069,0,5960⟩,
   ⟨5767,2,146,0,58385,1069,0,4192⟩,
   ⟨5800,1,211,0,121683,1069,0,4159⟩]

theorem plain369_checked : heavySlabs 836 5800 flat 0 369 34120 1400 plain369 = true := by decide +kernel

def sparse369 : List Slab :=
  [⟨7323,1,212,0,245920,1419,0,2636⟩,
   ⟨7500,0,268,0,392512,1425,0,2459⟩]

theorem sparse369_checked : end_slabs 369 34120 5800 sparse369 = true := by decide +kernel

theorem credit369 : acornReg 6 369 1644 31 = true := by decide +kernel

theorem toll369 : PairRay.Descent.toll 399 399 ≤ 34120*369 := by decide +kernel

set_option maxRecDepth 98000 in
set_option maxHeartbeats 180000000 in
theorem fee369_44 : PairRay.RankPrime.toll 369 399 44 399 ≤ 26335*369 := by decide +kernel

set_option maxRecDepth 98000 in
set_option maxHeartbeats 180000000 in
theorem fee369_47 : PairRay.RankPrime.toll 369 399 47 399 ≤ 26999*369 := by decide +kernel

set_option maxRecDepth 98000 in
set_option maxHeartbeats 180000000 in
theorem fee369_55 : PairRay.RankPrime.toll 369 399 55 399 ≤ 28194*369 := by decide +kernel
end Willow
end
end Conjectures.Erdos272
