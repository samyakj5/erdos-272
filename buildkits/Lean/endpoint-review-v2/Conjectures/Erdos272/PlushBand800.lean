module

public import Conjectures.Erdos272.PlushPrices800
public import Conjectures.Erdos272.CoveTablePear800k2
public import Conjectures.Erdos272.CoveTablePear800k21
public import Conjectures.Erdos272.CoveTablePear800k23
public import Conjectures.Erdos272.CoveTablePear800k24
public import Conjectures.Erdos272.CoveTablePear800k27
public import Conjectures.Erdos272.CoveTablePear800k36
public import Conjectures.Erdos272.CoveTableOak800k22
public import Conjectures.Erdos272.CoveTableOak800k23
public import Conjectures.Erdos272.CoveTableOak800k24
public import Conjectures.Erdos272.CoveTableOak800k25
public import Conjectures.Erdos272.CoveTableOak800k26
public import Conjectures.Erdos272.CoveTableOak800k27
public import Conjectures.Erdos272.CoveTableOak800k29
public import Conjectures.Erdos272.CoveTableOak800k33
public import Conjectures.Erdos272.CoveTableOak800k40

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.CoveCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

namespace WorstPoint
theorem Second.loose800 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 800 ≤ n) (hM : n ≤ 849) (hl : Y.card*3 < B.card*2)
    (hs : 10000*B.card ≤ 556*n) (h₂ : 2 ≤ B.card) : F.card ≤ szabo n := by
  have hn₀ : 740 ≤ n := by omega
  have hu : n ≤ 1319 := by omega
  have hs₀ : 50*B.card ≤ 3*n := by omega
  by_cases hy : 14 ≤ Y.card
  · by_cases hy22 : B.card ≤ 22
    · exact r.plush_cell h hn₀ hu (by change Y.card*3 < B.card*2; omega) hs₀
        (tableOak800k22 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
        priceOak800k22 (by omega) (by decide) saved800 (by decide) hn (by omega) (by decide) hy
    by_cases hy23 : B.card ≤ 23
    · exact r.plush_cell h hn₀ hu (by change Y.card*3 < B.card*2; omega) hs₀
        (tableOak800k23 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
        priceOak800k23 (by omega) (by decide) saved800 (by decide) hn (by omega) (by decide) hy
    by_cases hy24 : B.card ≤ 24
    · exact r.plush_cell h hn₀ hu (by change Y.card*3 < B.card*2; omega) hs₀
        (tableOak800k24 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
        priceOak800k24 (by omega) (by decide) saved800 (by decide) hn (by omega) (by decide) hy
    by_cases hy25 : B.card ≤ 25
    · exact r.plush_cell h hn₀ hu (by change Y.card*3 < B.card*2; omega) hs₀
        (tableOak800k25 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
        priceOak800k25 (by omega) (by decide) saved800 (by decide) hn (by omega) (by decide) hy
    by_cases hy26 : B.card ≤ 26
    · exact r.plush_cell h hn₀ hu (by change Y.card*3 < B.card*2; omega) hs₀
        (tableOak800k26 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
        priceOak800k26 (by omega) (by decide) saved800 (by decide) hn (by omega) (by decide) hy
    by_cases hy27 : B.card ≤ 28
    · exact r.plush_cell h hn₀ hu (by change Y.card*3 < B.card*2; omega) hs₀
        (tableOak800k27 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
        priceOak800k27 (by omega) (by decide) saved800 (by decide) hn (by omega) (by decide) hy
    by_cases hy29 : B.card ≤ 32
    · exact r.plush_cell h hn₀ hu (by change Y.card*3 < B.card*2; omega) hs₀
        (tableOak800k29 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
        priceOak800k29 (by omega) (by decide) saved800 (by decide) hn (by omega) (by decide) hy
    by_cases hy33 : B.card ≤ 39
    · exact r.plush_cell h hn₀ hu (by change Y.card*3 < B.card*2; omega) hs₀
        (tableOak800k33 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
        priceOak800k33 (by omega) (by decide) saved800 (by decide) hn (by omega) (by decide) hy
    exact r.plush_cell h hn₀ hu (by change Y.card*3 < B.card*2; omega) hs₀
      (tableOak800k40 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
      priceOak800k40 (by omega) (by decide) saved800 (by decide) hn (by omega) (by decide) hy
  by_cases hy2 : B.card ≤ 20
  · exact r.cove_cell h hn₀ hu (by change Y.card*3 < B.card*2; omega) hs₀
      (tablePear800k2 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
      pricePear800k2 (by omega) (by decide) (by decide)
  by_cases hy21 : B.card ≤ 22
  · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
      (tablePear800k21 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
      pricePear800k21 (by omega) (by decide) (by decide)
  by_cases hy23 : B.card ≤ 23
  · exact r.cove_cell h hn₀ hu (by change Y.card*17 < B.card*10; omega) hs₀
      (tablePear800k23 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
      pricePear800k23 (by omega) (by decide) (by decide)
  by_cases hy24 : B.card ≤ 26
  · exact r.cove_cell h hn₀ hu (by change Y.card*9 < B.card*5; omega) hs₀
      (tablePear800k24 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
      pricePear800k24 (by omega) (by decide) (by decide)
  by_cases hy27 : B.card ≤ 35
  · exact r.cove_cell h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
      (tablePear800k27 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
      pricePear800k27 (by omega) (by decide) (by decide)
  exact r.cove_cell h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
    (tablePear800k36 B.card (by omega) (by omega))
    (by decide) (by decide) (by change 800 ≤ n; omega) (by change n ≤ 849; omega)
    pricePear800k36 (by omega) (by decide) (by decide)

end WorstPoint
end
end Conjectures.Erdos272
