module

public import Conjectures.Erdos272.HazelDense
public import Conjectures.Erdos272.AcornBridge
public import Conjectures.Erdos272.FourHundredRegular

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace Hazel
open Oak
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q : ℕ} {S T : Block} {G A : Family} {a : ℤ}

set_option maxRecDepth 42000
set_option maxHeartbeats 96000000

def early400 : List Slab :=
  [⟨1000,10,38,2838,905,2392,81,8962⟩]

theorem early400_checked : heavySlabs 823 1000 plus 1 400 24787 985 early400 = true := by decide +kernel

def first400 : List Slab :=
  [⟨1028,10,39,2786,1114,2357,107,8934⟩,
   ⟨1073,9,40,2752,1360,2333,124,8889⟩,
   ⟨1129,9,41,2732,1667,2319,134,8833⟩,
   ⟨1200,9,44,2978,1989,2504,11,8762⟩]

theorem first400_checked : heavySlabs 823 1200 plus 1 400 26303 1000 first400 = true := by decide +kernel

def plain400 : List Slab :=
  [⟨1213,8,47,2726,2914,2363,137,8749⟩,
   ⟨1223,8,47,2710,2991,2352,145,8739⟩,
   ⟨1231,8,47,2700,3048,2345,150,8731⟩,
   ⟨1257,8,48,2700,3208,2345,150,8705⟩,
   ⟨1298,8,49,2672,3487,2326,164,8664⟩,
   ⟨1358,7,50,2672,3818,2326,164,8604⟩,
   ⟨1470,7,53,2628,4569,2297,186,8492⟩,
   ⟨1659,6,57,2576,5803,2264,212,8303⟩,
   ⟨1994,6,65,2490,8293,2212,255,7968⟩,
   ⟨2580,5,78,2310,13243,2116,345,7382⟩,
   ⟨4043,3,102,0,26316,1066,0,5919⟩,
   ⟨5800,2,160,0,64688,1066,0,4162⟩]

theorem plain400_checked : heavySlabs 836 5800 flat 0 400 32647 1200 plain400 = true := by decide +kernel

def sparse400 : List Slab :=
  [⟨7449,1,230,0,266800,1413,0,2513⟩,
   ⟨7500,0,295,0,439491,1414,0,2462⟩]

theorem sparse400_checked : end_slabs 400 32647 5800 sparse400 = true := by decide +kernel

theorem credit400 : acornReg 6 400 1646 50 = true := by decide +kernel

theorem toll400 : PairRay.Descent.toll 449 449 ≤ 32647*400 := by decide +kernel

set_option maxRecDepth 98000 in
set_option maxHeartbeats 180000000 in
theorem fee400_44 : PairRay.RankPrime.toll 400 449 44 449 ≤ 24787*400 := by decide +kernel

set_option maxRecDepth 98000 in
set_option maxHeartbeats 180000000 in
theorem fee400_53 : PairRay.RankPrime.toll 400 449 53 449 ≤ 26303*400 := by decide +kernel
end Hazel
end
end Conjectures.Erdos272
