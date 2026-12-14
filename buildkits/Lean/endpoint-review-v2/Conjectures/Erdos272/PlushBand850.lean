module

public import Conjectures.Erdos272.PlushPrices850
public import Conjectures.Erdos272.CoveTablePear850k2
public import Conjectures.Erdos272.CoveTablePear850k21
public import Conjectures.Erdos272.CoveTablePear850k24
public import Conjectures.Erdos272.CoveTablePear850k27
public import Conjectures.Erdos272.CoveTablePear850k36
public import Conjectures.Erdos272.CoveTableOak850k20
public import Conjectures.Erdos272.CoveTableOak850k22
public import Conjectures.Erdos272.CoveTableOak850k23
public import Conjectures.Erdos272.CoveTableOak850k24
public import Conjectures.Erdos272.CoveTableOak886k24
public import Conjectures.Erdos272.CoveTableOak850k25
public import Conjectures.Erdos272.CoveTableOak850k26
public import Conjectures.Erdos272.CoveTableOak850k27
public import Conjectures.Erdos272.CoveTableOak850k29
public import Conjectures.Erdos272.CoveTableOak850k33
public import Conjectures.Erdos272.CoveTableOak850k40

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
theorem Second.loose850 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 850 ≤ n) (hM : n ≤ 899) (hl : Y.card*7 < B.card*5)
    (hs : 10000*B.card ≤ 556*n) (h₂ : 2 ≤ B.card) : F.card ≤ szabo n := by
  have hn₀ : 740 ≤ n := by omega
  have hu : n ≤ 1319 := by omega
  have hs₀ : 50*B.card ≤ 3*n := by omega
  by_cases hy : 14 ≤ Y.card
  · by_cases hy20 : B.card ≤ 21
    · exact r.plush_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
        (tableOak850k20 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
        priceOak850k20 (by omega) (by decide) saved850 (by decide) hn (by omega) (by decide) hy
    by_cases hy22 : B.card ≤ 22
    · exact r.plush_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
        (tableOak850k22 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
        priceOak850k22 (by omega) (by decide) saved850 (by decide) hn (by omega) (by decide) hy
    by_cases hy23 : B.card ≤ 23
    · exact r.plush_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
        (tableOak850k23 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
        priceOak850k23 (by omega) (by decide) saved850 (by decide) hn (by omega) (by decide) hy
    by_cases hy24 : B.card ≤ 24
    · by_cases hn885 : n ≤ 885
      · exact r.plush_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
          (tableOak850k24 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 885; omega)
          priceOak850k24 (by omega) (by decide) saved850 (by decide) hn (by omega) (by decide) hy
      exact r.plush_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
        (tableOak886k24 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 886 ≤ n; omega) (by change n ≤ 899; omega)
        priceOak886k24 (by omega) (by decide) saved850 (by decide) hn (by omega) (by decide) hy
    by_cases hy25 : B.card ≤ 25
    · exact r.plush_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
        (tableOak850k25 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
        priceOak850k25 (by omega) (by decide) saved850 (by decide) hn (by omega) (by decide) hy
    by_cases hy26 : B.card ≤ 26
    · exact r.plush_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
        (tableOak850k26 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
        priceOak850k26 (by omega) (by decide) saved850 (by decide) hn (by omega) (by decide) hy
    by_cases hy27 : B.card ≤ 28
    · exact r.plush_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
        (tableOak850k27 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
        priceOak850k27 (by omega) (by decide) saved850 (by decide) hn (by omega) (by decide) hy
    by_cases hy29 : B.card ≤ 32
    · exact r.plush_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
        (tableOak850k29 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
        priceOak850k29 (by omega) (by decide) saved850 (by decide) hn (by omega) (by decide) hy
    by_cases hy33 : B.card ≤ 39
    · exact r.plush_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
        (tableOak850k33 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
        priceOak850k33 (by omega) (by decide) saved850 (by decide) hn (by omega) (by decide) hy
    exact r.plush_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
      (tableOak850k40 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
      priceOak850k40 (by omega) (by decide) saved850 (by decide) hn (by omega) (by decide) hy
  by_cases hy2 : B.card ≤ 20
  · exact r.cove_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀
      (tablePear850k2 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
      pricePear850k2 (by omega) (by decide) (by decide)
  by_cases hy21 : B.card ≤ 23
  · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
      (tablePear850k21 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
      pricePear850k21 (by omega) (by decide) (by decide)
  by_cases hy24 : B.card ≤ 26
  · exact r.cove_cell h hn₀ hu (by change Y.card*9 < B.card*5; omega) hs₀
      (tablePear850k24 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
      pricePear850k24 (by omega) (by decide) (by decide)
  by_cases hy27 : B.card ≤ 35
  · exact r.cove_cell h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
      (tablePear850k27 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
      pricePear850k27 (by omega) (by decide) (by decide)
  exact r.cove_cell h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
    (tablePear850k36 B.card (by omega) (by omega))
    (by decide) (by decide) (by change 850 ≤ n; omega) (by change n ≤ 899; omega)
    pricePear850k36 (by omega) (by decide) (by decide)

end WorstPoint
end
end Conjectures.Erdos272
