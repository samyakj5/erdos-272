module

public import Conjectures.Erdos272.SprucePrice0
public import Conjectures.Erdos272.SprucePrice1
public import Conjectures.Erdos272.SprucePrice2
public import Conjectures.Erdos272.SprucePrice3
public import Conjectures.Erdos272.SprucePrice4
public import Conjectures.Erdos272.SprucePrice5
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k13
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k14
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k15
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k16
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k17
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k18
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k19
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k20
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k21
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k22
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k23
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k24
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k25
public import Conjectures.Erdos272.CoveTableSpruce5b6n500k26
public import Conjectures.Erdos272.CoveTableSpruce5b6n500k27
public import Conjectures.Erdos272.CoveTableSpruce5b6n500k28
public import Conjectures.Erdos272.CoveTableSpruce5b6n500k29
public import Conjectures.Erdos272.CoveTableSpruce5b6n500k30
public import Conjectures.Erdos272.CoveTableSpruce5b6n500k31
public import Conjectures.Erdos272.CoveTableSpruce5b6n500k32
public import Conjectures.Erdos272.CoveTableSpruce5b6n500k33
public import Conjectures.Erdos272.CoveTableSpruce3b6n500k34
public import Conjectures.Erdos272.CoveTableSpruce3b3n500k35
public import Conjectures.Erdos272.CoveTableSpruce4b6n500k35
public import Conjectures.Erdos272.CoveTableSpruce3b4n500k36
public import Conjectures.Erdos272.CoveTableSpruce5b6n500k36
public import Conjectures.Erdos272.CoveTableSpruce3b5n500k37
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k37
public import Conjectures.Erdos272.CoveTableSpruce3b3n500k38
public import Conjectures.Erdos272.CoveTableSpruce4b5n500k38
public import Conjectures.Erdos272.CoveTableSpruce6b6n500k38
public import Conjectures.Erdos272.CoveTableSpruce7b7n500k38
public import Conjectures.Erdos272.CoveTableSpruce8b8n500k38
public import Conjectures.Erdos272.CoveTableSpruce9b9n500k38
public import Conjectures.Erdos272.CoveTableSpruce10b11n500k38
public import Conjectures.Erdos272.CoveTableSpruce3b3n505k38
public import Conjectures.Erdos272.CoveTableSpruce4b5n505k38
public import Conjectures.Erdos272.CoveTableSpruce6b6n505k38
public import Conjectures.Erdos272.CoveTableSpruce7b7n505k38
public import Conjectures.Erdos272.CoveTableSpruce3b4n510k38
public import Conjectures.Erdos272.CoveTableSpruce5b6n510k38
public import Conjectures.Erdos272.CoveTableSpruce7b7n510k38
public import Conjectures.Erdos272.CoveTableSpruce3b5n519k38
public import Conjectures.Erdos272.CoveTableSpruce6b7n519k38
public import Conjectures.Erdos272.CoveTableSpruce8b9n519k38
public import Conjectures.Erdos272.CoveTableSpruce3b6n538k38
public import Conjectures.Erdos272.CoveTableSpruce7b11n538k38
public import Conjectures.Erdos272.CoveTableSpruce3b4n500k39
public import Conjectures.Erdos272.CoveTableSpruce5b5n500k39
public import Conjectures.Erdos272.CoveTableSpruce3b4n507k40
public import Conjectures.Erdos272.CoveTableSpruce3b4n519k41
public import Conjectures.Erdos272.CoveTableSpruce3b4n532k42
public import Conjectures.Erdos272.CoveTableSpruce3b4n545k43
public import Conjectures.Erdos272.CoveTableSpruce3b4n557k44
public import Conjectures.Erdos272.CoveTableSpruce3b4n570k45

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
theorem Second.spruce500 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 500 ≤ n) (hM : n ≤ 574) (hl : 13 ≤ B.card)
    (hs : 10000*B.card ≤ 790*n) (hk : 3 ≤ Y.card)
    (h₁ : B.card ≤ 25 → 6 ≤ Y.card) (h₂ : B.card ≤ 33 → 5 ≤ Y.card)
    (h₃ : B.card ≤ 37 → Y.card ≤ 6) (h₄ : B.card = 38 → Y.card ≤ 11)
    (h₅ : B.card = 39 → Y.card ≤ 5) (h₆ : 40 ≤ B.card → Y.card ≤ 4) : F.card ≤ szabo n := by
  by_cases h0 : B.card < 30
  · by_cases h1 : B.card < 22
    · by_cases h2 : B.card < 18
      · by_cases h3 : B.card < 16
        · by_cases h4 : B.card < 15
          · by_cases h5 : B.card < 14
            · exact r.mangrove h (by omega) (by omega) (by change Y.card*13 < B.card*7; omega)
                cSpruce6b6n500k13_13 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
                priceSpruce6b6n500k13 (by omega) (by decide) feeSpruce6b6n500k13 (by decide) (by omega) (by omega) (by decide) (by omega)
            exact r.mangrove h (by omega) (by omega) (by change Y.card*14 < B.card*7; omega)
              cSpruce6b6n500k14_14 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
              priceSpruce6b6n500k14 (by omega) (by decide) feeSpruce6b6n500k14 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*15 < B.card*7; omega)
            cSpruce6b6n500k15_15 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
            priceSpruce6b6n500k15 (by omega) (by decide) feeSpruce6b6n500k15 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h4 : B.card < 17
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*16 < B.card*7; omega)
            cSpruce6b6n500k16_16 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
            priceSpruce6b6n500k16 (by omega) (by decide) feeSpruce6b6n500k16 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*17 < B.card*7; omega)
          cSpruce6b6n500k17_17 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce6b6n500k17 (by omega) (by decide) feeSpruce6b6n500k17 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h3 : B.card < 20
      · by_cases h4 : B.card < 19
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*18 < B.card*7; omega)
            cSpruce6b6n500k18_18 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
            priceSpruce6b6n500k18 (by omega) (by decide) feeSpruce6b6n500k18 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*7; omega)
          cSpruce6b6n500k19_19 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce6b6n500k19 (by omega) (by decide) feeSpruce6b6n500k19 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h4 : B.card < 21
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*7; omega)
          cSpruce6b6n500k20_20 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce6b6n500k20 (by omega) (by decide) feeSpruce6b6n500k20 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*21 < B.card*7; omega)
        cSpruce6b6n500k21_21 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceSpruce6b6n500k21 (by omega) (by decide) feeSpruce6b6n500k21 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h2 : B.card < 26
    · by_cases h3 : B.card < 24
      · by_cases h4 : B.card < 23
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*22 < B.card*7; omega)
            cSpruce6b6n500k22_22 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
            priceSpruce6b6n500k22 (by omega) (by decide) feeSpruce6b6n500k22 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*23 < B.card*7; omega)
          cSpruce6b6n500k23_23 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce6b6n500k23 (by omega) (by decide) feeSpruce6b6n500k23 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h4 : B.card < 25
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*24 < B.card*7; omega)
          cSpruce6b6n500k24_24 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce6b6n500k24 (by omega) (by decide) feeSpruce6b6n500k24 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*7; omega)
        cSpruce6b6n500k25_25 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceSpruce6b6n500k25 (by omega) (by decide) feeSpruce6b6n500k25 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : B.card < 28
    · by_cases h4 : B.card < 27
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*7; omega)
          cSpruce5b6n500k26_26 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce5b6n500k26 (by omega) (by decide) feeSpruce5b6n500k26 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*7; omega)
        cSpruce5b6n500k27_27 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceSpruce5b6n500k27 (by omega) (by decide) feeSpruce5b6n500k27 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : B.card < 29
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*28 < B.card*7; omega)
        cSpruce5b6n500k28_28 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceSpruce5b6n500k28 (by omega) (by decide) feeSpruce5b6n500k28 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*29 < B.card*7; omega)
      cSpruce5b6n500k29_29 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
      priceSpruce5b6n500k29 (by omega) (by decide) feeSpruce5b6n500k29 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h1 : B.card < 38
  · by_cases h2 : B.card < 34
    · by_cases h3 : B.card < 32
      · by_cases h4 : B.card < 31
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*7; omega)
            cSpruce5b6n500k30_30 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
            priceSpruce5b6n500k30 (by omega) (by decide) feeSpruce5b6n500k30 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*31 < B.card*7; omega)
          cSpruce5b6n500k31_31 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce5b6n500k31 (by omega) (by decide) feeSpruce5b6n500k31 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h4 : B.card < 33
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*32 < B.card*7; omega)
          cSpruce5b6n500k32_32 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce5b6n500k32 (by omega) (by decide) feeSpruce5b6n500k32 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*33 < B.card*7; omega)
        cSpruce5b6n500k33_33 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceSpruce5b6n500k33 (by omega) (by decide) feeSpruce5b6n500k33 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : B.card < 36
    · by_cases h4 : B.card < 35
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*34 < B.card*7; omega)
          cSpruce3b6n500k34_34 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce3b6n500k34 (by omega) (by decide) feeSpruce3b6n500k34 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h5 : Y.card < 4
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*35 < B.card*4; omega)
          cSpruce3b3n500k35_35 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce3b3n500k35 (by omega) (by decide) feeSpruce3b3n500k35 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*35 < B.card*7; omega)
        cSpruce4b6n500k35_35 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceSpruce4b6n500k35 (by omega) (by decide) feeSpruce4b6n500k35 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : B.card < 37
    · by_cases h5 : Y.card < 5
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*36 < B.card*5; omega)
          cSpruce3b4n500k36_36 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce3b4n500k36 (by omega) (by decide) feeSpruce3b4n500k36 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*36 < B.card*7; omega)
        cSpruce5b6n500k36_36 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceSpruce5b6n500k36 (by omega) (by decide) feeSpruce5b6n500k36 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h5 : Y.card < 6
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*6; omega)
        cSpruce3b5n500k37_37 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceSpruce3b5n500k37 (by omega) (by decide) feeSpruce3b5n500k37 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*7; omega)
      cSpruce6b6n500k37_37 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
      priceSpruce6b6n500k37 (by omega) (by decide) feeSpruce6b6n500k37 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h2 : B.card < 42
  · by_cases h3 : B.card < 40
    · by_cases h4 : B.card < 39
      · by_cases h5 : n < 538
        · by_cases h6 : Y.card < 10
          · by_cases h7 : n < 519
            · by_cases h8 : Y.card < 8
              · by_cases h9 : n < 510
                · by_cases h10 : n < 505
                  · by_cases h11 : Y.card < 6
                    · by_cases h12 : Y.card < 4
                      · exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*4; omega)
                          cSpruce3b3n500k38_38 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 504; omega)
                          priceSpruce3b3n500k38 (by omega) (by decide) feeSpruce3b3n500k38 (by decide) (by omega) (by omega) (by decide) (by omega)
                      exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*6; omega)
                        cSpruce4b5n500k38_38 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 504; omega)
                        priceSpruce4b5n500k38 (by omega) (by decide) feeSpruce4b5n500k38 (by decide) (by omega) (by omega) (by decide) (by omega)
                    by_cases h12 : Y.card < 7
                    · exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*7; omega)
                        cSpruce6b6n500k38_38 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 504; omega)
                        priceSpruce6b6n500k38 (by omega) (by decide) feeSpruce6b6n500k38 (by decide) (by omega) (by omega) (by decide) (by omega)
                    exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*8; omega)
                      cSpruce7b7n500k38_38 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 504; omega)
                      priceSpruce7b7n500k38 (by omega) (by decide) feeSpruce7b7n500k38 (by decide) (by omega) (by omega) (by decide) (by omega)
                  by_cases h11 : Y.card < 6
                  · by_cases h12 : Y.card < 4
                    · exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*4; omega)
                        cSpruce3b3n505k38_38 (by decide) (by decide) (by change 505 ≤ n; omega) (by change n ≤ 509; omega)
                        priceSpruce3b3n505k38 (by omega) (by decide) feeSpruce3b3n505k38 (by decide) (by omega) (by omega) (by decide) (by omega)
                    exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*6; omega)
                      cSpruce4b5n505k38_38 (by decide) (by decide) (by change 505 ≤ n; omega) (by change n ≤ 509; omega)
                      priceSpruce4b5n505k38 (by omega) (by decide) feeSpruce4b5n505k38 (by decide) (by omega) (by omega) (by decide) (by omega)
                  by_cases h12 : Y.card < 7
                  · exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*7; omega)
                      cSpruce6b6n505k38_38 (by decide) (by decide) (by change 505 ≤ n; omega) (by change n ≤ 509; omega)
                      priceSpruce6b6n505k38 (by omega) (by decide) feeSpruce6b6n505k38 (by decide) (by omega) (by omega) (by decide) (by omega)
                  exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*8; omega)
                    cSpruce7b7n505k38_38 (by decide) (by decide) (by change 505 ≤ n; omega) (by change n ≤ 509; omega)
                    priceSpruce7b7n505k38 (by omega) (by decide) feeSpruce7b7n505k38 (by decide) (by omega) (by omega) (by decide) (by omega)
                by_cases h10 : Y.card < 7
                · by_cases h11 : Y.card < 5
                  · exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*5; omega)
                      cSpruce3b4n510k38_38 (by decide) (by decide) (by change 510 ≤ n; omega) (by change n ≤ 518; omega)
                      priceSpruce3b4n510k38 (by omega) (by decide) feeSpruce3b4n510k38 (by decide) (by omega) (by omega) (by decide) (by omega)
                  exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*7; omega)
                    cSpruce5b6n510k38_38 (by decide) (by decide) (by change 510 ≤ n; omega) (by change n ≤ 518; omega)
                    priceSpruce5b6n510k38 (by omega) (by decide) feeSpruce5b6n510k38 (by decide) (by omega) (by omega) (by decide) (by omega)
                exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*8; omega)
                  cSpruce7b7n510k38_38 (by decide) (by decide) (by change 510 ≤ n; omega) (by change n ≤ 518; omega)
                  priceSpruce7b7n510k38 (by omega) (by decide) feeSpruce7b7n510k38 (by decide) (by omega) (by omega) (by decide) (by omega)
              by_cases h9 : Y.card < 9
              · exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*9; omega)
                  cSpruce8b8n500k38_38 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 518; omega)
                  priceSpruce8b8n500k38 (by omega) (by decide) feeSpruce8b8n500k38 (by decide) (by omega) (by omega) (by decide) (by omega)
              exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*10; omega)
                cSpruce9b9n500k38_38 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 518; omega)
                priceSpruce9b9n500k38 (by omega) (by decide) feeSpruce9b9n500k38 (by decide) (by omega) (by omega) (by decide) (by omega)
            by_cases h8 : Y.card < 8
            · by_cases h9 : Y.card < 6
              · exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*6; omega)
                  cSpruce3b5n519k38_38 (by decide) (by decide) (by change 519 ≤ n; omega) (by change n ≤ 537; omega)
                  priceSpruce3b5n519k38 (by omega) (by decide) feeSpruce3b5n519k38 (by decide) (by omega) (by omega) (by decide) (by omega)
              exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*8; omega)
                cSpruce6b7n519k38_38 (by decide) (by decide) (by change 519 ≤ n; omega) (by change n ≤ 537; omega)
                priceSpruce6b7n519k38 (by omega) (by decide) feeSpruce6b7n519k38 (by decide) (by omega) (by omega) (by decide) (by omega)
            exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*10; omega)
              cSpruce8b9n519k38_38 (by decide) (by decide) (by change 519 ≤ n; omega) (by change n ≤ 537; omega)
              priceSpruce8b9n519k38 (by omega) (by decide) feeSpruce8b9n519k38 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*12; omega)
            cSpruce10b11n500k38_38 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 537; omega)
            priceSpruce10b11n500k38 (by omega) (by decide) feeSpruce10b11n500k38 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h6 : Y.card < 7
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*7; omega)
            cSpruce3b6n538k38_38 (by decide) (by decide) (by change 538 ≤ n; omega) (by change n ≤ 574; omega)
            priceSpruce3b6n538k38 (by omega) (by decide) feeSpruce3b6n538k38 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*12; omega)
          cSpruce7b11n538k38_38 (by decide) (by decide) (by change 538 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce7b11n538k38 (by omega) (by decide) feeSpruce7b11n538k38 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h5 : Y.card < 5
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*39 < B.card*5; omega)
          cSpruce3b4n500k39_39 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
          priceSpruce3b4n500k39 (by omega) (by decide) feeSpruce3b4n500k39 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*39 < B.card*6; omega)
        cSpruce5b5n500k39_39 (by decide) (by decide) (by change 500 ≤ n; omega) (by change n ≤ 574; omega)
        priceSpruce5b5n500k39 (by omega) (by decide) feeSpruce5b5n500k39 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : B.card < 41
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*40 < B.card*5; omega)
        cSpruce3b4n507k40_40 (by decide) (by decide) (by change 507 ≤ n; omega) (by change n ≤ 574; omega)
        priceSpruce3b4n507k40 (by omega) (by decide) feeSpruce3b4n507k40 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*41 < B.card*5; omega)
      cSpruce3b4n519k41_41 (by decide) (by decide) (by change 519 ≤ n; omega) (by change n ≤ 574; omega)
      priceSpruce3b4n519k41 (by omega) (by decide) feeSpruce3b4n519k41 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h3 : B.card < 44
  · by_cases h4 : B.card < 43
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*42 < B.card*5; omega)
        cSpruce3b4n532k42_42 (by decide) (by decide) (by change 532 ≤ n; omega) (by change n ≤ 574; omega)
        priceSpruce3b4n532k42 (by omega) (by decide) feeSpruce3b4n532k42 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*43 < B.card*5; omega)
      cSpruce3b4n545k43_43 (by decide) (by decide) (by change 545 ≤ n; omega) (by change n ≤ 574; omega)
      priceSpruce3b4n545k43 (by omega) (by decide) feeSpruce3b4n545k43 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h4 : B.card < 45
  · exact r.mangrove h (by omega) (by omega) (by change Y.card*44 < B.card*5; omega)
      cSpruce3b4n557k44_44 (by decide) (by decide) (by change 557 ≤ n; omega) (by change n ≤ 574; omega)
      priceSpruce3b4n557k44 (by omega) (by decide) feeSpruce3b4n557k44 (by decide) (by omega) (by omega) (by decide) (by omega)
  exact r.mangrove h (by omega) (by omega) (by change Y.card*45 < B.card*5; omega)
    cSpruce3b4n570k45_45 (by decide) (by decide) (by change 570 ≤ n; omega) (by change n ≤ 574; omega)
    priceSpruce3b4n570k45 (by omega) (by decide) feeSpruce3b4n570k45 (by decide) (by omega) (by omega) (by decide) (by omega)
end WorstPoint
end
end Conjectures.Erdos272
