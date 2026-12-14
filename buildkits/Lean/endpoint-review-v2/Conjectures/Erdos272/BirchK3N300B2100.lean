module

public import Conjectures.Erdos272.BirchWin

/-! Height interval (2100, 7100] in ten-thousandths of board size. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical

namespace Birch
open WorstPoint Dominant ReserveGrid
variable {n : ℕ} {c x : ℤ} {F : Family} {B Y : Block}

set_option maxRecDepth 100000
set_option maxHeartbeats 140000000

private def slabs : List Slab :=
  [⟨2195,4,62,2412,10608,2192,294,7755⟩,
   ⟨2311,4,64,2386,11662,2178,307,7639⟩,
   ⟨2488,4,68,2338,13376,2153,331,7462⟩,
   ⟨2725,4,73,2312,15850,2140,344,7225⟩,
   ⟨3278,3,80,0,21800,1082,0,6672⟩,
   ⟨4245,3,97,0,31796,1082,0,5705⟩,
   ⟨5429,2,126,0,53487,1082,0,4521⟩,
   ⟨6360,1,161,0,87406,1082,0,3590⟩,
   ⟨6741,1,189,0,120204,1082,0,3209⟩,
   ⟨7100,0,201,0,135494,1082,0,2850⟩]

private theorem cap : acornReg 3 300 (2*839) 69 = true := by decide +kernel
private theorem fee : PairRay.Descent.toll 368 368 ≤ 40924*300 := by decide +kernel
private theorem rows : heavySlabs 839 7100 flat 0 300 40924 2100 slabs = true := by decide +kernel

theorem winBirchK3N300B2100 (w : Witness F n c B) (r : Second F c x Y)
    (hy : 2 ≤ Y.card) (hb : Y.card ≤ B.card)
    (hn : 300 ≤ n) (hm : n ≤ 368) (hl : 44 ≤ B.card)
    (ha : 2100*n < 10000*B.card) (hz : 10000*B.card ≤ 7100*n) : F.card ≤ szabo n :=
  w.birch (zs:=slabs) (k:=3) (v:=839) (K:=0) (s:=40924) r hy hb (by decide) hn hm (by decide) hl ha hz
    (.inl rfl) (by decide) cap (.inl ⟨rfl,fee⟩) (.inr rows)

end Birch
end
end Conjectures.Erdos272
