module

public import Conjectures.Erdos272.PlushPrices690
public import Conjectures.Erdos272.CoveTableLemon690k10
public import Conjectures.Erdos272.CoveTableLemon690k21
public import Conjectures.Erdos272.CoveTableLemon690k22
public import Conjectures.Erdos272.CoveTableLemon707k22
public import Conjectures.Erdos272.CoveTableLemon690k25
public import Conjectures.Erdos272.CoveTableLemon690k27
public import Conjectures.Erdos272.CoveTableLemon690k29
public import Conjectures.Erdos272.CoveTableLemon690k32
public import Conjectures.Erdos272.CoveTableLemon690k39
public import Conjectures.Erdos272.CoveTableHazel690k21
public import Conjectures.Erdos272.CoveTableHazel690k22
public import Conjectures.Erdos272.CoveTableHazel690k23
public import Conjectures.Erdos272.CoveTableHazel707k23
public import Conjectures.Erdos272.CoveTableHazel690k24
public import Conjectures.Erdos272.CoveTableHazel726k24
public import Conjectures.Erdos272.CoveTableHazel690k25
public import Conjectures.Erdos272.CoveTableHazel701k25
public import Conjectures.Erdos272.CoveTableHazel718k25
public import Conjectures.Erdos272.CoveTableHazel690k26
public import Conjectures.Erdos272.CoveTableHazel714k26
public import Conjectures.Erdos272.CoveTableHazel690k27
public import Conjectures.Erdos272.CoveTableHazel726k27
public import Conjectures.Erdos272.CoveTableHazel690k28
public import Conjectures.Erdos272.CoveTableHazel697k28
public import Conjectures.Erdos272.CoveTableHazel690k31
public import Conjectures.Erdos272.CoveTableHazel690k37
public import Conjectures.Erdos272.CoveTableHazel690k43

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
theorem Second.loose690 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 690 ≤ n) (hM : n ≤ 739) (hl : Y.card*8 < B.card*5)
    (hs : 10000*B.card ≤ 600*n) (h₂ : 2 ≤ B.card) : F.card ≤ szabo n := by
  have hn₀ : 632 ≤ n := by omega
  have hu : n ≤ 1319 := by omega
  have hs₀ : 50*B.card ≤ 3*n := by omega
  have hr := h.regular632 (by omega) (by omega)
  by_cases hy₀ : 6 ≤ Y.card
  case neg => exact r.little690 h hn hM hr (by omega) (by omega) (by omega)
  by_cases hy : 13 ≤ Y.card
  · by_cases hy21 : B.card ≤ 21
    · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableHazel690k21 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
        priceHazel690k21 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
    by_cases hy22 : B.card ≤ 22
    · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableHazel690k22 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
        priceHazel690k22 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
    by_cases hy23 : B.card ≤ 23
    · by_cases hn706 : n ≤ 706
      · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
          (tableHazel690k23 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 706; omega)
          priceHazel690k23 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
      exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableHazel707k23 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 707 ≤ n; omega) (by change n ≤ 739; omega)
        priceHazel707k23 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
    by_cases hy24 : B.card ≤ 24
    · by_cases hn725 : n ≤ 725
      · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
          (tableHazel690k24 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 725; omega)
          priceHazel690k24 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
      exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableHazel726k24 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 726 ≤ n; omega) (by change n ≤ 739; omega)
        priceHazel726k24 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
    by_cases hy25 : B.card ≤ 25
    · by_cases hn700 : n ≤ 700
      · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
          (tableHazel690k25 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 700; omega)
          priceHazel690k25 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
      by_cases hn717 : n ≤ 717
      · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
          (tableHazel701k25 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 701 ≤ n; omega) (by change n ≤ 717; omega)
          priceHazel701k25 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
      exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableHazel718k25 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 718 ≤ n; omega) (by change n ≤ 739; omega)
        priceHazel718k25 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
    by_cases hy26 : B.card ≤ 26
    · by_cases hn713 : n ≤ 713
      · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
          (tableHazel690k26 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 713; omega)
          priceHazel690k26 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
      exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableHazel714k26 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 714 ≤ n; omega) (by change n ≤ 739; omega)
        priceHazel714k26 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
    by_cases hy27 : B.card ≤ 27
    · by_cases hn725 : n ≤ 725
      · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
          (tableHazel690k27 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 725; omega)
          priceHazel690k27 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
      exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableHazel726k27 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 726 ≤ n; omega) (by change n ≤ 739; omega)
        priceHazel726k27 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
    by_cases hy28 : B.card ≤ 30
    · by_cases hn696 : n ≤ 696
      · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
          (tableHazel690k28 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 696; omega)
          priceHazel690k28 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
      exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableHazel697k28 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 697 ≤ n; omega) (by change n ≤ 739; omega)
        priceHazel697k28 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
    by_cases hy31 : B.card ≤ 36
    · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableHazel690k31 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
        priceHazel690k31 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
    by_cases hy37 : B.card ≤ 42
    · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
        (tableHazel690k37 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
        priceHazel690k37 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
    exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
      (tableHazel690k43 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
      priceHazel690k43 (by omega) (by decide) saved690 (by decide) hn (by omega) (by decide) hy
  by_cases hy10 : B.card ≤ 20
  · exact r.acorn_plus h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀
      (tableLemon690k10 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
      priceLemon690k10 (by omega) (by decide) savedLow690 (by decide) hn (by omega) (by decide) hy₀
  by_cases hy21 : B.card ≤ 21
  · exact r.acorn_plus h hn₀ hu (by change Y.card*17 < B.card*10; omega) hs₀
      (tableLemon690k21 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
      priceLemon690k21 (by omega) (by decide) savedLow690 (by decide) hn (by omega) (by decide) hy₀
  by_cases hy22 : B.card ≤ 24
  · by_cases hn706 : n ≤ 706
    · exact r.acorn_plus h hn₀ hu (by change Y.card*9 < B.card*5; omega) hs₀
        (tableLemon690k22 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 706; omega)
        priceLemon690k22 (by omega) (by decide) savedLow690 (by decide) hn (by omega) (by decide) hy₀
    exact r.acorn_plus h hn₀ hu (by change Y.card*9 < B.card*5; omega) hs₀
      (tableLemon707k22 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 707 ≤ n; omega) (by change n ≤ 739; omega)
      priceLemon707k22 (by omega) (by decide) savedLow690 (by decide) hn (by omega) (by decide) hy₀
  by_cases hy25 : B.card ≤ 26
  · exact r.acorn_plus h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
      (tableLemon690k25 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
      priceLemon690k25 (by omega) (by decide) savedLow690 (by decide) hn (by omega) (by decide) hy₀
  by_cases hy27 : B.card ≤ 28
  · exact r.acorn_plus h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
      (tableLemon690k27 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
      priceLemon690k27 (by omega) (by decide) savedLow690 (by decide) hn (by omega) (by decide) hy₀
  by_cases hy29 : B.card ≤ 31
  · exact r.acorn_plus h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
      (tableLemon690k29 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
      priceLemon690k29 (by omega) (by decide) savedLow690 (by decide) hn (by omega) (by decide) hy₀
  by_cases hy32 : B.card ≤ 38
  · exact r.acorn_plus h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
      (tableLemon690k32 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
      priceLemon690k32 (by omega) (by decide) savedLow690 (by decide) hn (by omega) (by decide) hy₀
  exact r.acorn_plus h hn₀ hu (by change Y.card*2 < B.card*1; omega) hs₀
    (tableLemon690k39 B.card (by omega) (by omega))
    (by decide) (by decide) (by change 690 ≤ n; omega) (by change n ≤ 739; omega)
    priceLemon690k39 (by omega) (by decide) savedLow690 (by decide) hn (by omega) (by decide) hy₀

end WorstPoint
end
end Conjectures.Erdos272
