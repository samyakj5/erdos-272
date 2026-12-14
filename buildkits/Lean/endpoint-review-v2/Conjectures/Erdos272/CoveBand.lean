module

public import Conjectures.Erdos272.CoveSolo
public import Conjectures.Erdos272.CoveTableSolo900k2
public import Conjectures.Erdos272.CoveTableSolo900k19
public import Conjectures.Erdos272.CoveTableSolo900k22
public import Conjectures.Erdos272.CoveTableSolo900k24
public import Conjectures.Erdos272.CoveTableSolo900k25
public import Conjectures.Erdos272.CoveTableSolo900k26
public import Conjectures.Erdos272.CoveTableSolo956k26
public import Conjectures.Erdos272.CoveTableSolo900k27
public import Conjectures.Erdos272.CoveTableSolo980k27
public import Conjectures.Erdos272.CoveTableSolo900k28
public import Conjectures.Erdos272.CoveTableSolo956k28
public import Conjectures.Erdos272.CoveTableSolo900k30
public import Conjectures.Erdos272.CoveTableSolo980k30
public import Conjectures.Erdos272.CoveTableSolo900k33
public import Conjectures.Erdos272.CoveTableSolo900k37
public import Conjectures.Erdos272.CoveTableSolo900k45
public import Conjectures.Erdos272.CovePrices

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
theorem Second.loose900 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 900 ≤ n) (hM : n ≤ 999) (hl : Y.card*8 < B.card*5)
    (hs : 10000*B.card ≤ 519*n) (h₂ : 2 ≤ B.card) : F.card ≤ szabo n := by
  have hn₀ : 740 ≤ n := by omega
  have hu : n ≤ 1319 := by omega
  have hs₀ : 50*B.card ≤ 3*n := by omega
  by_cases hy2 : B.card ≤ 18
  · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k2 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 999; omega)
      coveFeeSolo900k2 (by omega) (by decide) (by decide)
  by_cases hy19 : B.card ≤ 21
  · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k19 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 999; omega)
      coveFeeSolo900k19 (by omega) (by decide) (by decide)
  by_cases hy22 : B.card ≤ 23
  · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k22 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 999; omega)
      coveFeeSolo900k22 (by omega) (by decide) (by decide)
  by_cases hy24 : B.card ≤ 24
  · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k24 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 999; omega)
      coveFeeSolo900k24 (by omega) (by decide) (by decide)
  by_cases hy25 : B.card ≤ 25
  · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k25 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 999; omega)
      coveFeeSolo900k25 (by omega) (by decide) (by decide)
  by_cases hy26 : B.card ≤ 26
  · by_cases hn955 : n ≤ 955
    · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k26 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 955; omega)
        coveFeeSolo900k26 (by omega) (by decide) (by decide)
    exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo956k26 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 956 ≤ n; omega) (by change n ≤ 999; omega)
      coveFeeSolo956k26 (by omega) (by decide) (by decide)
  by_cases hy27 : B.card ≤ 27
  · by_cases hn979 : n ≤ 979
    · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k27 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 979; omega)
        coveFeeSolo900k27 (by omega) (by decide) (by decide)
    exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo980k27 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 980 ≤ n; omega) (by change n ≤ 999; omega)
      coveFeeSolo980k27 (by omega) (by decide) (by decide)
  by_cases hy28 : B.card ≤ 29
  · by_cases hn955 : n ≤ 955
    · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k28 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 955; omega)
        coveFeeSolo900k28 (by omega) (by decide) (by decide)
    exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo956k28 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 956 ≤ n; omega) (by change n ≤ 999; omega)
      coveFeeSolo956k28 (by omega) (by decide) (by decide)
  by_cases hy30 : B.card ≤ 32
  · by_cases hn979 : n ≤ 979
    · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k30 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 979; omega)
        coveFeeSolo900k30 (by omega) (by decide) (by decide)
    exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo980k30 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 980 ≤ n; omega) (by change n ≤ 999; omega)
      coveFeeSolo980k30 (by omega) (by decide) (by decide)
  by_cases hy33 : B.card ≤ 36
  · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k33 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 999; omega)
      coveFeeSolo900k33 (by omega) (by decide) (by decide)
  by_cases hy37 : B.card ≤ 44
  · exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k37 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 999; omega)
      coveFeeSolo900k37 (by omega) (by decide) (by decide)
  exact r.cove_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo900k45 B.card (by omega) (by omega))
    (by decide) (by decide) (by change 900 ≤ n; omega) (by change n ≤ 999; omega)
    coveFeeSolo900k45 (by omega) (by decide) (by decide)

end WorstPoint
end
end Conjectures.Erdos272
