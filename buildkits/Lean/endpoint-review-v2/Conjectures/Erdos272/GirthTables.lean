module

public import Conjectures.Erdos272.GirthList
public import Conjectures.Erdos272.AcornBridge
public import Conjectures.Erdos272.FourFiftyRegular

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace Girth
open Oak
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q : ℕ} {S T : Block} {G A : Family} {a : ℤ}

set_option maxRecDepth 42000
set_option maxHeartbeats 96000000

def early450 : List Slab :=
  [⟨810,12,35,2800,0,2359,100,9156⟩,
   ⟨818,12,35,2834,1,2384,83,9148⟩,
   ⟨823,12,35,2856,7,2400,72,9143⟩,
   ⟨841,12,36,2856,106,2400,72,9125⟩,
   ⟨852,12,36,2856,171,2400,72,9114⟩,
   ⟨874,12,37,2856,296,2400,72,9092⟩,
   ⟨900,11,38,2912,409,2443,44,9066⟩]

theorem early450_checked : heavySlabs 823 900 highFee 3 450 22164 800 early450 = true := by decide +kernel

def first450 : List Slab :=
  [⟨928,11,39,2818,692,2376,91,9038⟩,
   ⟨959,11,40,2846,866,2397,77,9007⟩,
   ⟨1009,10,42,2834,1193,2388,83,8957⟩,
   ⟨1071,10,44,2826,1613,2382,87,8895⟩,
   ⟨1160,9,47,2782,2251,2350,109,8806⟩,
   ⟨1200,8,51,3000,2916,2518,0,8766⟩]

theorem first450_checked : heavySlabs 823 1200 highFee 3 450 24249 900 first450 = true := by decide +kernel

def second450 : List Slab :=
  [⟨1257,8,53,2746,3614,2369,127,8709⟩,
   ⟨1328,8,55,2678,4235,2322,161,8638⟩,
   ⟨1428,7,58,2672,5030,2318,164,8538⟩,
   ⟨1574,7,63,2628,6368,2289,186,8392⟩,
   ⟨1769,6,69,2600,8260,2271,200,8197⟩,
   ⟨2033,5,78,2522,11276,2223,239,7933⟩,
   ⟨2358,4,90,2426,15871,2168,287,7608⟩,
   ⟨2695,4,105,2350,22409,2128,325,7271⟩,
   ⟨2995,3,120,2298,30042,2102,351,6971⟩,
   ⟨3247,3,133,0,39833,1060,0,6719⟩,
   ⟨3433,3,145,0,47081,1060,0,6533⟩,
   ⟨3500,2,153,0,52524,1060,0,6466⟩]

theorem second450_checked : heavySlabs 835 3500 highFee 3 450 29950 1200 second450 = true := by decide +kernel

def plain450 : List Slab :=
  [⟨3873,2,156,0,54600,1060,0,6093⟩,
   ⟨4528,2,173,0,67002,1060,0,5438⟩,
   ⟨5418,2,202,0,91465,1060,0,4548⟩,
   ⟨5800,1,242,0,131115,1060,0,4166⟩]

theorem plain450_checked : heavySlabs 835 5800 planeTotal 0 450 29950 3500 plain450 = true := by decide +kernel

def sparse450 : List Slab :=
  [⟨7500,1,259,0,300440,1402,0,2466⟩]

theorem sparse450_checked : end_slabs 450 29950 5800 sparse450 = true := by decide +kernel

theorem credit450 : acornReg 6 450 1646 50 = true := by decide +kernel

theorem toll450 : PairRay.Descent.toll 499 499 ≤ 29950*450 := by decide +kernel

set_option maxRecDepth 98000 in
set_option maxHeartbeats 180000000 in
theorem fee450_44 : PairRay.RankPrime.toll 450 499 44 499 ≤ 22164*450 := by decide +kernel

set_option maxRecDepth 98000 in
set_option maxHeartbeats 180000000 in
theorem fee450_59 : PairRay.RankPrime.toll 450 499 59 499 ≤ 24249*450 := by decide +kernel
end Girth
end
end Conjectures.Erdos272
