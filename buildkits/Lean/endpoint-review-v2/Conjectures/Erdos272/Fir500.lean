module

public import Conjectures.Erdos272.FirPrice0
public import Conjectures.Erdos272.FirPrice1
public import Conjectures.Erdos272.FirPrice2
public import Conjectures.Erdos272.FirPrice3
public import Conjectures.Erdos272.FirPrice4
public import Conjectures.Erdos272.CoveTableFir7b7n500k15
public import Conjectures.Erdos272.CoveTableFir7b7n500k16
public import Conjectures.Erdos272.CoveTableFir7b8n500k17
public import Conjectures.Erdos272.CoveTableFir7b8n500k18
public import Conjectures.Erdos272.CoveTableFir7b9n500k19
public import Conjectures.Erdos272.CoveTableFir7b9n500k20
public import Conjectures.Erdos272.CoveTableFir7b9n500k21
public import Conjectures.Erdos272.CoveTableFir7b9n500k22
public import Conjectures.Erdos272.CoveTableFir7b9n500k23
public import Conjectures.Erdos272.CoveTableFir7b9n500k24
public import Conjectures.Erdos272.CoveTableFir7b9n500k25
public import Conjectures.Erdos272.CoveTableFir7b7n500k26
public import Conjectures.Erdos272.CoveTableFir8b9n500k26
public import Conjectures.Erdos272.CoveTableFir7b7n500k27
public import Conjectures.Erdos272.CoveTableFir8b9n500k27
public import Conjectures.Erdos272.CoveTableFir7b7n500k28
public import Conjectures.Erdos272.CoveTableFir8b9n500k28
public import Conjectures.Erdos272.CoveTableFir7b8n500k29
public import Conjectures.Erdos272.CoveTableFir9b9n500k29
public import Conjectures.Erdos272.CoveTableFir7b8n500k30
public import Conjectures.Erdos272.CoveTableFir9b9n500k30
public import Conjectures.Erdos272.CoveTableFir7b7n500k31
public import Conjectures.Erdos272.CoveTableFir8b9n500k31
public import Conjectures.Erdos272.CoveTableFir7b9n538k31
public import Conjectures.Erdos272.CoveTableFir7b8n500k32
public import Conjectures.Erdos272.CoveTableFir9b9n500k32
public import Conjectures.Erdos272.CoveTableFir7b9n538k32
public import Conjectures.Erdos272.CoveTableFir7b8n500k33
public import Conjectures.Erdos272.CoveTableFir9b9n500k33
public import Conjectures.Erdos272.CoveTableFir7b9n538k33
public import Conjectures.Erdos272.CoveTableFir7b8n500k34
public import Conjectures.Erdos272.CoveTableFir9b9n500k34
public import Conjectures.Erdos272.CoveTableFir7b9n519k34
public import Conjectures.Erdos272.CoveTableFir7b9n538k34
public import Conjectures.Erdos272.CoveTableFir7b8n500k35
public import Conjectures.Erdos272.CoveTableFir9b9n500k35
public import Conjectures.Erdos272.CoveTableFir7b9n519k35
public import Conjectures.Erdos272.CoveTableFir7b9n538k35
public import Conjectures.Erdos272.CoveTableFir7b8n500k36
public import Conjectures.Erdos272.CoveTableFir9b9n500k36
public import Conjectures.Erdos272.CoveTableFir7b9n519k36
public import Conjectures.Erdos272.CoveTableFir7b9n538k36
public import Conjectures.Erdos272.CoveTableFir7b7n500k37
public import Conjectures.Erdos272.CoveTableFir8b8n500k37
public import Conjectures.Erdos272.CoveTableFir9b9n500k37
public import Conjectures.Erdos272.CoveTableFir7b7n519k37
public import Conjectures.Erdos272.CoveTableFir8b9n519k37
public import Conjectures.Erdos272.CoveTableFir7b9n538k37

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
theorem Second.fir500 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 500 ≤ n) (hM : n ≤ 574) (hl : 2*Y.card < B.card)
    (hs : B.card ≤ 37) (hk : 7 ≤ Y.card) (ht : Y.card ≤ 9) : F.card ≤ szabo n := by
  by_cases h0 : B.card < 27
  · by_cases h1 : B.card < 21
    · by_cases h2 : B.card < 18
      · by_cases h3 : B.card < 17
        · by_cases h4 : B.card < 16
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*15 < B.card*8; omega)
              cFir7b7n500k15_15 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
              priceFir7b7n500k15 (by omega) (by decide) feeFir7b7n500k15 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*16 < B.card*8; omega)
            cFir7b7n500k16_16 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
            priceFir7b7n500k16 (by omega) (by decide) feeFir7b7n500k16 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*17 < B.card*9; omega)
          cFir7b8n500k17_17 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceFir7b8n500k17 (by omega) (by decide) feeFir7b8n500k17 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h3 : B.card < 20
      · by_cases h4 : B.card < 19
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*18 < B.card*9; omega)
            cFir7b8n500k18_18 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
            priceFir7b8n500k18 (by omega) (by decide) feeFir7b8n500k18 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*10; omega)
          cFir7b9n500k19_19 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceFir7b9n500k19 (by omega) (by decide) feeFir7b9n500k19 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*10; omega)
        cFir7b9n500k20_20 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceFir7b9n500k20 (by omega) (by decide) feeFir7b9n500k20 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h2 : B.card < 24
    · by_cases h3 : B.card < 23
      · by_cases h4 : B.card < 22
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*21 < B.card*10; omega)
            cFir7b9n500k21_21 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
            priceFir7b9n500k21 (by omega) (by decide) feeFir7b9n500k21 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*22 < B.card*10; omega)
          cFir7b9n500k22_22 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceFir7b9n500k22 (by omega) (by decide) feeFir7b9n500k22 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*23 < B.card*10; omega)
        cFir7b9n500k23_23 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceFir7b9n500k23 (by omega) (by decide) feeFir7b9n500k23 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : B.card < 26
    · by_cases h4 : B.card < 25
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*24 < B.card*10; omega)
          cFir7b9n500k24_24 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceFir7b9n500k24 (by omega) (by decide) feeFir7b9n500k24 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*10; omega)
        cFir7b9n500k25_25 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceFir7b9n500k25 (by omega) (by decide) feeFir7b9n500k25 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : Y.card < 8
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*8; omega)
        cFir7b7n500k26_26 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceFir7b7n500k26 (by omega) (by decide) feeFir7b7n500k26 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*10; omega)
      cFir8b9n500k26_26 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
      priceFir8b9n500k26 (by omega) (by decide) feeFir8b9n500k26 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h1 : B.card < 33
  · by_cases h2 : B.card < 30
    · by_cases h3 : B.card < 29
      · by_cases h4 : B.card < 28
        · by_cases h5 : Y.card < 8
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*8; omega)
              cFir7b7n500k27_27 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
              priceFir7b7n500k27 (by omega) (by decide) feeFir7b7n500k27 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*10; omega)
            cFir8b9n500k27_27 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
            priceFir8b9n500k27 (by omega) (by decide) feeFir8b9n500k27 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h5 : Y.card < 8
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*28 < B.card*8; omega)
            cFir7b7n500k28_28 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
            priceFir7b7n500k28 (by omega) (by decide) feeFir7b7n500k28 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*28 < B.card*10; omega)
          cFir8b9n500k28_28 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceFir8b9n500k28 (by omega) (by decide) feeFir8b9n500k28 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h4 : Y.card < 9
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*29 < B.card*9; omega)
          cFir7b8n500k29_29 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceFir7b8n500k29 (by omega) (by decide) feeFir7b8n500k29 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*29 < B.card*10; omega)
        cFir9b9n500k29_29 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceFir9b9n500k29 (by omega) (by decide) feeFir9b9n500k29 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : B.card < 32
    · by_cases h4 : B.card < 31
      · by_cases h5 : Y.card < 9
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*9; omega)
            cFir7b8n500k30_30 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
            priceFir7b8n500k30 (by omega) (by decide) feeFir7b8n500k30 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*10; omega)
          cFir9b9n500k30_30 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceFir9b9n500k30 (by omega) (by decide) feeFir9b9n500k30 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h5 : n < 538
      · by_cases h6 : Y.card < 8
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*31 < B.card*8; omega)
            cFir7b7n500k31_31 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 537; omega)
            priceFir7b7n500k31 (by omega) (by decide) feeFir7b7n500k31 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*31 < B.card*10; omega)
          cFir8b9n500k31_31 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 537; omega)
          priceFir8b9n500k31 (by omega) (by decide) feeFir8b9n500k31 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*31 < B.card*10; omega)
        cFir7b9n538k31_31 (by decide) (by decide) (by change 538 ≤ n; omega) (by change n ≤ 574; omega)
        priceFir7b9n538k31 (by omega) (by decide) feeFir7b9n538k31 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : n < 538
    · by_cases h5 : Y.card < 9
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*32 < B.card*9; omega)
          cFir7b8n500k32_32 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 537; omega)
          priceFir7b8n500k32 (by omega) (by decide) feeFir7b8n500k32 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*32 < B.card*10; omega)
        cFir9b9n500k32_32 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 537; omega)
        priceFir9b9n500k32 (by omega) (by decide) feeFir9b9n500k32 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*32 < B.card*10; omega)
      cFir7b9n538k32_32 (by decide) (by decide) (by change 538 ≤ n; omega) (by change n ≤ 574; omega)
      priceFir7b9n538k32 (by omega) (by decide) feeFir7b9n538k32 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h2 : B.card < 36
  · by_cases h3 : B.card < 35
    · by_cases h4 : B.card < 34
      · by_cases h5 : n < 538
        · by_cases h6 : Y.card < 9
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*33 < B.card*9; omega)
              cFir7b8n500k33_33 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 537; omega)
              priceFir7b8n500k33 (by omega) (by decide) feeFir7b8n500k33 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*33 < B.card*10; omega)
            cFir9b9n500k33_33 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 537; omega)
            priceFir9b9n500k33 (by omega) (by decide) feeFir9b9n500k33 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*33 < B.card*10; omega)
          cFir7b9n538k33_33 (by decide) (by decide) (by change 538 ≤ n; omega) (by change n ≤ 574; omega)
          priceFir7b9n538k33 (by omega) (by decide) feeFir7b9n538k33 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h5 : n < 538
      · by_cases h6 : n < 519
        · by_cases h7 : Y.card < 9
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*34 < B.card*9; omega)
              cFir7b8n500k34_34 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 518; omega)
              priceFir7b8n500k34 (by omega) (by decide) feeFir7b8n500k34 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*34 < B.card*10; omega)
            cFir9b9n500k34_34 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 518; omega)
            priceFir9b9n500k34 (by omega) (by decide) feeFir9b9n500k34 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*34 < B.card*10; omega)
          cFir7b9n519k34_34 (by decide) (by decide) (by change 519 ≤ n; omega) (by change n ≤ 537; omega)
          priceFir7b9n519k34 (by omega) (by decide) feeFir7b9n519k34 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*34 < B.card*10; omega)
        cFir7b9n538k34_34 (by decide) (by decide) (by change 538 ≤ n; omega) (by change n ≤ 574; omega)
        priceFir7b9n538k34 (by omega) (by decide) feeFir7b9n538k34 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : n < 538
    · by_cases h5 : n < 519
      · by_cases h6 : Y.card < 9
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*35 < B.card*9; omega)
            cFir7b8n500k35_35 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 518; omega)
            priceFir7b8n500k35 (by omega) (by decide) feeFir7b8n500k35 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*35 < B.card*10; omega)
          cFir9b9n500k35_35 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 518; omega)
          priceFir9b9n500k35 (by omega) (by decide) feeFir9b9n500k35 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*35 < B.card*10; omega)
        cFir7b9n519k35_35 (by decide) (by decide) (by change 519 ≤ n; omega) (by change n ≤ 537; omega)
        priceFir7b9n519k35 (by omega) (by decide) feeFir7b9n519k35 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*35 < B.card*10; omega)
      cFir7b9n538k35_35 (by decide) (by decide) (by change 538 ≤ n; omega) (by change n ≤ 574; omega)
      priceFir7b9n538k35 (by omega) (by decide) feeFir7b9n538k35 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h3 : B.card < 37
  · by_cases h4 : n < 538
    · by_cases h5 : n < 519
      · by_cases h6 : Y.card < 9
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*36 < B.card*9; omega)
            cFir7b8n500k36_36 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 518; omega)
            priceFir7b8n500k36 (by omega) (by decide) feeFir7b8n500k36 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*36 < B.card*10; omega)
          cFir9b9n500k36_36 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 518; omega)
          priceFir9b9n500k36 (by omega) (by decide) feeFir9b9n500k36 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*36 < B.card*10; omega)
        cFir7b9n519k36_36 (by decide) (by decide) (by change 519 ≤ n; omega) (by change n ≤ 537; omega)
        priceFir7b9n519k36 (by omega) (by decide) feeFir7b9n519k36 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*36 < B.card*10; omega)
      cFir7b9n538k36_36 (by decide) (by decide) (by change 538 ≤ n; omega) (by change n ≤ 574; omega)
      priceFir7b9n538k36 (by omega) (by decide) feeFir7b9n538k36 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h4 : n < 538
  · by_cases h5 : n < 519
    · by_cases h6 : Y.card < 9
      · by_cases h7 : Y.card < 8
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*8; omega)
            cFir7b7n500k37_37 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 518; omega)
            priceFir7b7n500k37 (by omega) (by decide) feeFir7b7n500k37 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*9; omega)
          cFir8b8n500k37_37 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 518; omega)
          priceFir8b8n500k37 (by omega) (by decide) feeFir8b8n500k37 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*10; omega)
        cFir9b9n500k37_37 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 518; omega)
        priceFir9b9n500k37 (by omega) (by decide) feeFir9b9n500k37 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h6 : Y.card < 8
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*8; omega)
        cFir7b7n519k37_37 (by decide) (by decide) (by change 519 ≤ n; omega) (by change n ≤ 537; omega)
        priceFir7b7n519k37 (by omega) (by decide) feeFir7b7n519k37 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*10; omega)
      cFir8b9n519k37_37 (by decide) (by decide) (by change 519 ≤ n; omega) (by change n ≤ 537; omega)
      priceFir8b9n519k37 (by omega) (by decide) feeFir8b9n519k37 (by decide) (by omega) (by omega) (by decide) (by omega)
  exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*10; omega)
    cFir7b9n538k37_37 (by decide) (by decide) (by change 538 ≤ n; omega) (by change n ≤ 574; omega)
    priceFir7b9n538k37 (by omega) (by decide) feeFir7b9n538k37 (by decide) (by omega) (by omega) (by decide) (by omega)
end WorstPoint
end
end Conjectures.Erdos272
