module

public import Conjectures.Erdos272.AcornTop
public import Conjectures.Erdos272.DescentReg
public import Conjectures.Erdos272.DescentLowerGiven

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q : ℕ} {S T : Block} {G A : Family} {a : ℤ}

set_option maxRecDepth 42000
set_option maxHeartbeats 12000000

def acornFee (k : ℕ) := fineTotal k + 7176

def dense632 : List Slab :=
  [⟨864,12,49,2944,976,2498,28,9112⟩,
   ⟨920,11,53,2914,1665,2474,43,9056⟩,
   ⟨972,11,57,2914,2330,2474,43,9004⟩,
   ⟨1023,10,60,2900,2932,2463,50,8953⟩,
   ⟨1078,9,63,2852,3592,2426,74,8898⟩,
   ⟨1138,9,67,2820,4402,2402,90,8838⟩,
   ⟨1204,8,70,2820,5146,2402,90,8772⟩,
   ⟨1282,8,75,2790,6240,2380,105,8694⟩,
   ⟨1383,7,80,2776,7480,2370,112,8593⟩,
   ⟨1495,7,86,2718,9175,2329,141,8481⟩,
   ⟨1646,6,93,2662,11241,2291,169,8330⟩,
   ⟨1826,6,103,2636,14317,2274,182,8150⟩,
   ⟨2064,5,114,2560,18256,2226,220,7912⟩,
   ⟨2376,4,129,2484,24141,2181,258,7600⟩,
   ⟨2706,4,149,2382,33020,2125,309,7270⟩,
   ⟨3000,3,170,2802,43200,2389,99,6976⟩]

theorem dense632_checked : heavySlabs 3000 acornFee 1 632 23825 800 dense632 = true := by decide +kernel

def plain632 : List Slab :=
  [⟨3093,3,188,2262,54138,2066,369,6883⟩,
   ⟨3207,3,194,0,60004,1048,1501,6769⟩,
   ⟨3387,3,201,0,64460,1048,1501,6589⟩,
   ⟨3915,2,213,0,72143,1048,1501,6061⟩,
   ⟨4545,2,246,0,96309,1048,1501,5431⟩,
   ⟨5083,2,286,0,129987,1048,1501,4893⟩,
   ⟨5800,1,320,0,162656,1048,1501,4176⟩]

theorem plain632_checked : heavySlabs 5800 fineTotal 0 632 23825 3000 plain632 = true := by decide +kernel

def sparse632 : List Slab :=
  [⟨6455,1,364,0,422240,1660,1501,3521⟩,
   ⟨6653,1,405,0,522854,1686,1501,3323⟩,
   ⟨6708,1,418,0,556190,1688,1501,3268⟩,
   ⟨7445,0,421,0,564812,1688,1501,2531⟩,
   ⟨7500,0,468,0,696852,1663,1501,2476⟩]

theorem sparse632_checked : end_slabs 632 23825 5800 sparse632 = true := by decide +kernel

theorem toll632 : PairRay.Descent.toll 739 739 ≤ 23825*632 := by decide +kernel

end WorstPoint
end
end Conjectures.Erdos272

