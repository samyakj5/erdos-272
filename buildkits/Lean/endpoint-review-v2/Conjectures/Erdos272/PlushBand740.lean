module

public import Conjectures.Erdos272.PlushPrices740
public import Conjectures.Erdos272.CoveTablePear740k2
public import Conjectures.Erdos272.CoveTablePear740k21
public import Conjectures.Erdos272.CoveTablePear740k22
public import Conjectures.Erdos272.CoveTablePear776k22
public import Conjectures.Erdos272.CoveTablePear740k25
public import Conjectures.Erdos272.CoveTablePear776k25
public import Conjectures.Erdos272.CoveTablePear740k32
public import Conjectures.Erdos272.CoveTablePear740k39
public import Conjectures.Erdos272.CoveTableOak740k21
public import Conjectures.Erdos272.CoveTableOak740k22
public import Conjectures.Erdos272.CoveTableOak740k23
public import Conjectures.Erdos272.CoveTableOak740k24
public import Conjectures.Erdos272.CoveTableOak740k25
public import Conjectures.Erdos272.CoveTableOak740k26
public import Conjectures.Erdos272.CoveTableOak776k26
public import Conjectures.Erdos272.CoveTableOak740k27
public import Conjectures.Erdos272.CoveTableOak740k28
public import Conjectures.Erdos272.CoveTableOak740k31
public import Conjectures.Erdos272.CoveTableOak740k37
public import Conjectures.Erdos272.CoveTableOak740k43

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
theorem Second.loose740 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 740 ≤ n) (hM : n ≤ 799) (hl : Y.card*8 < B.card*5)
    (hs : 10000*B.card ≤ 582*n) (h₂ : 2 ≤ B.card) : F.card ≤ szabo n := by
  have hn₀ : 740 ≤ n := by omega
  have hu : n ≤ 1319 := by omega
  have hs₀ : 50*B.card ≤ 3*n := by omega
  by_cases hy : 13 ≤ Y.card
  · by_cases hy21 : B.card ≤ 21
    · exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableOak740k21 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
        priceOak740k21 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
    by_cases hy22 : B.card ≤ 22
    · exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableOak740k22 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
        priceOak740k22 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
    by_cases hy23 : B.card ≤ 23
    · exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableOak740k23 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
        priceOak740k23 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
    by_cases hy24 : B.card ≤ 24
    · exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableOak740k24 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
        priceOak740k24 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
    by_cases hy25 : B.card ≤ 25
    · exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableOak740k25 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
        priceOak740k25 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
    by_cases hy26 : B.card ≤ 26
    · by_cases hn775 : n ≤ 775
      · exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
          (tableOak740k26 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 775; omega)
          priceOak740k26 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
      exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableOak776k26 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 776 ≤ n; omega) (by change n ≤ 799; omega)
        priceOak776k26 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
    by_cases hy27 : B.card ≤ 27
    · exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableOak740k27 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
        priceOak740k27 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
    by_cases hy28 : B.card ≤ 30
    · exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableOak740k28 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
        priceOak740k28 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
    by_cases hy31 : B.card ≤ 36
    · exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableOak740k31 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
        priceOak740k31 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
    by_cases hy37 : B.card ≤ 42
    · exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableOak740k37 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
        priceOak740k37 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
    exact r.plush_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
      (tableOak740k43 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
      priceOak740k43 (by omega) (by decide) saved740 (by decide) hn (by omega) (by decide) hy
  by_cases hy2 : B.card ≤ 20
  · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
      (tablePear740k2 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
      pricePear740k2 (by omega) (by decide) (by decide)
  by_cases hy21 : B.card ≤ 21
  · exact r.cove_cell h hn₀ hu (by change Y.card*17 < B.card*10; omega) hs₀
      (tablePear740k21 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
      pricePear740k21 (by omega) (by decide) (by decide)
  by_cases hy22 : B.card ≤ 24
  · by_cases hn775 : n ≤ 775
    · exact r.cove_cell h hn₀ hu (by change Y.card*9 < B.card*5; omega) hs₀
        (tablePear740k22 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 775; omega)
        pricePear740k22 (by omega) (by decide) (by decide)
    exact r.cove_cell h hn₀ hu (by change Y.card*9 < B.card*5; omega) hs₀
      (tablePear776k22 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 776 ≤ n; omega) (by change n ≤ 799; omega)
      pricePear776k22 (by omega) (by decide) (by decide)
  by_cases hy25 : B.card ≤ 31
  · by_cases hn775 : n ≤ 775
    · exact r.cove_cell h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
        (tablePear740k25 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 775; omega)
        pricePear740k25 (by omega) (by decide) (by decide)
    exact r.cove_cell h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
      (tablePear776k25 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 776 ≤ n; omega) (by change n ≤ 799; omega)
      pricePear776k25 (by omega) (by decide) (by decide)
  by_cases hy32 : B.card ≤ 38
  · exact r.cove_cell h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
      (tablePear740k32 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
      pricePear740k32 (by omega) (by decide) (by decide)
  exact r.cove_cell h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
    (tablePear740k39 B.card (by omega) (by omega))
    (by decide) (by decide) (by change 740 ≤ n; omega) (by change n ≤ 799; omega)
    pricePear740k39 (by omega) (by decide) (by decide)

end WorstPoint
end
end Conjectures.Erdos272
