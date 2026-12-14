module

public import Conjectures.Erdos272.CypressPrice0
public import Conjectures.Erdos272.CypressPrice1
public import Conjectures.Erdos272.CypressPrice2
public import Conjectures.Erdos272.CypressPrice3
public import Conjectures.Erdos272.CypressPrice4
public import Conjectures.Erdos272.CoveTableCypress6b6n450k13
public import Conjectures.Erdos272.CoveTableCypress6b6n450k14
public import Conjectures.Erdos272.CoveTableCypress6b7n450k15
public import Conjectures.Erdos272.CoveTableCypress6b7n450k16
public import Conjectures.Erdos272.CoveTableCypress6b8n450k17
public import Conjectures.Erdos272.CoveTableCypress6b8n450k18
public import Conjectures.Erdos272.CoveTableCypress6b8n450k19
public import Conjectures.Erdos272.CoveTableCypress9b9n450k19
public import Conjectures.Erdos272.CoveTableCypress6b7n454k19
public import Conjectures.Erdos272.CoveTableCypress8b9n454k19
public import Conjectures.Erdos272.CoveTableCypress6b8n457k19
public import Conjectures.Erdos272.CoveTableCypress9b9n457k19
public import Conjectures.Erdos272.CoveTableCypress6b7n463k19
public import Conjectures.Erdos272.CoveTableCypress8b9n463k19
public import Conjectures.Erdos272.CoveTableCypress6b6n475k19
public import Conjectures.Erdos272.CoveTableCypress7b9n475k19
public import Conjectures.Erdos272.CoveTableCypress6b8n450k20
public import Conjectures.Erdos272.CoveTableCypress9b9n450k20
public import Conjectures.Erdos272.CoveTableCypress6b8n451k20
public import Conjectures.Erdos272.CoveTableCypress9b9n451k20
public import Conjectures.Erdos272.CoveTableCypress6b8n452k20
public import Conjectures.Erdos272.CoveTableCypress9b9n452k20
public import Conjectures.Erdos272.CoveTableCypress6b8n454k20
public import Conjectures.Erdos272.CoveTableCypress9b9n454k20
public import Conjectures.Erdos272.CoveTableCypress6b8n457k20
public import Conjectures.Erdos272.CoveTableCypress9b9n457k20
public import Conjectures.Erdos272.CoveTableCypress6b7n463k20
public import Conjectures.Erdos272.CoveTableCypress8b9n463k20
public import Conjectures.Erdos272.CoveTableCypress6b6n475k20
public import Conjectures.Erdos272.CoveTableCypress7b9n475k20
public import Conjectures.Erdos272.CoveTableCypress6b8n450k21
public import Conjectures.Erdos272.CoveTableCypress5b5n450k22
public import Conjectures.Erdos272.CoveTableCypress6b8n450k22
public import Conjectures.Erdos272.CoveTableCypress5b5n450k23
public import Conjectures.Erdos272.CoveTableCypress5b5n450k24
public import Conjectures.Erdos272.CoveTableCypress5b5n450k25
public import Conjectures.Erdos272.CoveTableCypress5b5n450k26
public import Conjectures.Erdos272.CoveTableCypress5b5n450k27
public import Conjectures.Erdos272.CoveTableCypress5b5n450k28
public import Conjectures.Erdos272.CoveTableCypress4b5n450k29
public import Conjectures.Erdos272.CoveTableCypress4b5n450k30
public import Conjectures.Erdos272.CoveTableCypress4b5n450k31
public import Conjectures.Erdos272.CoveTableCypress4b5n450k32
public import Conjectures.Erdos272.CoveTableCypress4b5n450k33
public import Conjectures.Erdos272.CoveTableCypress4b4n450k34
public import Conjectures.Erdos272.CoveTableCypress5b5n450k34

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
theorem Second.cypress450 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 450 ≤ n) (hM : n ≤ 499) (hl : 2*Y.card < B.card)
    (hs : B.card ≤ 34) (hk : 4 ≤ Y.card) (ht : Y.card ≤ 9)
    (h₁ : B.card ≤ 21 → 6 ≤ Y.card) (h₂ : B.card ≤ 28 → 5 ≤ Y.card)
    (h₃ : 23 ≤ B.card → Y.card ≤ 5) (h₄ : 21 ≤ B.card → Y.card ≤ 8) : F.card ≤ szabo n := by
  by_cases h0 : B.card < 24
  · by_cases h1 : B.card < 19
    · by_cases h2 : B.card < 16
      · by_cases h3 : B.card < 15
        · by_cases h4 : B.card < 14
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*13 < B.card*7; omega)
              cCypress6b6n450k13_13 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
              priceCypress6b6n450k13 (by omega) (by decide) feeCypress6b6n450k13 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*14 < B.card*7; omega)
            cCypress6b6n450k14_14 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
            priceCypress6b6n450k14 (by omega) (by decide) feeCypress6b6n450k14 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*15 < B.card*8; omega)
          cCypress6b7n450k15_15 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
          priceCypress6b7n450k15 (by omega) (by decide) feeCypress6b7n450k15 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h3 : B.card < 18
      · by_cases h4 : B.card < 17
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*16 < B.card*8; omega)
            cCypress6b7n450k16_16 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
            priceCypress6b7n450k16 (by omega) (by decide) feeCypress6b7n450k16 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*17 < B.card*9; omega)
          cCypress6b8n450k17_17 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
          priceCypress6b8n450k17 (by omega) (by decide) feeCypress6b8n450k17 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*18 < B.card*9; omega)
        cCypress6b8n450k18_18 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
        priceCypress6b8n450k18 (by omega) (by decide) feeCypress6b8n450k18 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h2 : B.card < 22
    · by_cases h3 : B.card < 21
      · by_cases h4 : B.card < 20
        · by_cases h5 : n < 463
          · by_cases h6 : n < 457
            · by_cases h7 : n < 454
              · by_cases h8 : Y.card < 9
                · exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*9; omega)
                    cCypress6b8n450k19_19 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 453; omega)
                    priceCypress6b8n450k19 (by omega) (by decide) feeCypress6b8n450k19 (by decide) (by omega) (by omega) (by decide) (by omega)
                exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*10; omega)
                  cCypress9b9n450k19_19 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 453; omega)
                  priceCypress9b9n450k19 (by omega) (by decide) feeCypress9b9n450k19 (by decide) (by omega) (by omega) (by decide) (by omega)
              by_cases h8 : Y.card < 8
              · exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*8; omega)
                  cCypress6b7n454k19_19 (by decide) (by decide) (by change 454 ≤ n; omega) (by change n ≤ 456; omega)
                  priceCypress6b7n454k19 (by omega) (by decide) feeCypress6b7n454k19 (by decide) (by omega) (by omega) (by decide) (by omega)
              exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*10; omega)
                cCypress8b9n454k19_19 (by decide) (by decide) (by change 454 ≤ n; omega) (by change n ≤ 456; omega)
                priceCypress8b9n454k19 (by omega) (by decide) feeCypress8b9n454k19 (by decide) (by omega) (by omega) (by decide) (by omega)
            by_cases h7 : Y.card < 9
            · exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*9; omega)
                cCypress6b8n457k19_19 (by decide) (by decide) (by change 457 ≤ n; omega) (by change n ≤ 462; omega)
                priceCypress6b8n457k19 (by omega) (by decide) feeCypress6b8n457k19 (by decide) (by omega) (by omega) (by decide) (by omega)
            exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*10; omega)
              cCypress9b9n457k19_19 (by decide) (by decide) (by change 457 ≤ n; omega) (by change n ≤ 462; omega)
              priceCypress9b9n457k19 (by omega) (by decide) feeCypress9b9n457k19 (by decide) (by omega) (by omega) (by decide) (by omega)
          by_cases h6 : n < 475
          · by_cases h7 : Y.card < 8
            · exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*8; omega)
                cCypress6b7n463k19_19 (by decide) (by decide) (by change 463 ≤ n; omega) (by change n ≤ 474; omega)
                priceCypress6b7n463k19 (by omega) (by decide) feeCypress6b7n463k19 (by decide) (by omega) (by omega) (by decide) (by omega)
            exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*10; omega)
              cCypress8b9n463k19_19 (by decide) (by decide) (by change 463 ≤ n; omega) (by change n ≤ 474; omega)
              priceCypress8b9n463k19 (by omega) (by decide) feeCypress8b9n463k19 (by decide) (by omega) (by omega) (by decide) (by omega)
          by_cases h7 : Y.card < 7
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*7; omega)
              cCypress6b6n475k19_19 (by decide) (by decide) (by change 475 ≤ n; omega) (by change n ≤ 499; omega)
              priceCypress6b6n475k19 (by omega) (by decide) feeCypress6b6n475k19 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*10; omega)
            cCypress7b9n475k19_19 (by decide) (by decide) (by change 475 ≤ n; omega) (by change n ≤ 499; omega)
            priceCypress7b9n475k19 (by omega) (by decide) feeCypress7b9n475k19 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h5 : n < 457
        · by_cases h6 : n < 452
          · by_cases h7 : n < 451
            · by_cases h8 : Y.card < 9
              · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*9; omega)
                  cCypress6b8n450k20_20 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 450; omega)
                  priceCypress6b8n450k20 (by omega) (by decide) feeCypress6b8n450k20 (by decide) (by omega) (by omega) (by decide) (by omega)
              exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*10; omega)
                cCypress9b9n450k20_20 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 450; omega)
                priceCypress9b9n450k20 (by omega) (by decide) feeCypress9b9n450k20 (by decide) (by omega) (by omega) (by decide) (by omega)
            by_cases h8 : Y.card < 9
            · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*9; omega)
                cCypress6b8n451k20_20 (by decide) (by decide) (by change 451 ≤ n; omega) (by change n ≤ 451; omega)
                priceCypress6b8n451k20 (by omega) (by decide) feeCypress6b8n451k20 (by decide) (by omega) (by omega) (by decide) (by omega)
            exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*10; omega)
              cCypress9b9n451k20_20 (by decide) (by decide) (by change 451 ≤ n; omega) (by change n ≤ 451; omega)
              priceCypress9b9n451k20 (by omega) (by decide) feeCypress9b9n451k20 (by decide) (by omega) (by omega) (by decide) (by omega)
          by_cases h7 : n < 454
          · by_cases h8 : Y.card < 9
            · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*9; omega)
                cCypress6b8n452k20_20 (by decide) (by decide) (by change 452 ≤ n; omega) (by change n ≤ 453; omega)
                priceCypress6b8n452k20 (by omega) (by decide) feeCypress6b8n452k20 (by decide) (by omega) (by omega) (by decide) (by omega)
            exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*10; omega)
              cCypress9b9n452k20_20 (by decide) (by decide) (by change 452 ≤ n; omega) (by change n ≤ 453; omega)
              priceCypress9b9n452k20 (by omega) (by decide) feeCypress9b9n452k20 (by decide) (by omega) (by omega) (by decide) (by omega)
          by_cases h8 : Y.card < 9
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*9; omega)
              cCypress6b8n454k20_20 (by decide) (by decide) (by change 454 ≤ n; omega) (by change n ≤ 456; omega)
              priceCypress6b8n454k20 (by omega) (by decide) feeCypress6b8n454k20 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*10; omega)
            cCypress9b9n454k20_20 (by decide) (by decide) (by change 454 ≤ n; omega) (by change n ≤ 456; omega)
            priceCypress9b9n454k20 (by omega) (by decide) feeCypress9b9n454k20 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h6 : n < 475
        · by_cases h7 : n < 463
          · by_cases h8 : Y.card < 9
            · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*9; omega)
                cCypress6b8n457k20_20 (by decide) (by decide) (by change 457 ≤ n; omega) (by change n ≤ 462; omega)
                priceCypress6b8n457k20 (by omega) (by decide) feeCypress6b8n457k20 (by decide) (by omega) (by omega) (by decide) (by omega)
            exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*10; omega)
              cCypress9b9n457k20_20 (by decide) (by decide) (by change 457 ≤ n; omega) (by change n ≤ 462; omega)
              priceCypress9b9n457k20 (by omega) (by decide) feeCypress9b9n457k20 (by decide) (by omega) (by omega) (by decide) (by omega)
          by_cases h8 : Y.card < 8
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*8; omega)
              cCypress6b7n463k20_20 (by decide) (by decide) (by change 463 ≤ n; omega) (by change n ≤ 474; omega)
              priceCypress6b7n463k20 (by omega) (by decide) feeCypress6b7n463k20 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*10; omega)
            cCypress8b9n463k20_20 (by decide) (by decide) (by change 463 ≤ n; omega) (by change n ≤ 474; omega)
            priceCypress8b9n463k20 (by omega) (by decide) feeCypress8b9n463k20 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h7 : Y.card < 7
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*7; omega)
            cCypress6b6n475k20_20 (by decide) (by decide) (by change 475 ≤ n; omega) (by change n ≤ 499; omega)
            priceCypress6b6n475k20 (by omega) (by decide) feeCypress6b6n475k20 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*10; omega)
          cCypress7b9n475k20_20 (by decide) (by decide) (by change 475 ≤ n; omega) (by change n ≤ 499; omega)
          priceCypress7b9n475k20 (by omega) (by decide) feeCypress7b9n475k20 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*21 < B.card*9; omega)
        cCypress6b8n450k21_21 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
        priceCypress6b8n450k21 (by omega) (by decide) feeCypress6b8n450k21 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : B.card < 23
    · by_cases h4 : Y.card < 6
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*22 < B.card*6; omega)
          cCypress5b5n450k22_22 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
          priceCypress5b5n450k22 (by omega) (by decide) feeCypress5b5n450k22 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*22 < B.card*9; omega)
        cCypress6b8n450k22_22 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
        priceCypress6b8n450k22 (by omega) (by decide) feeCypress6b8n450k22 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*23 < B.card*6; omega)
      cCypress5b5n450k23_23 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
      priceCypress5b5n450k23 (by omega) (by decide) feeCypress5b5n450k23 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h1 : B.card < 30
  · by_cases h2 : B.card < 27
    · by_cases h3 : B.card < 26
      · by_cases h4 : B.card < 25
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*24 < B.card*6; omega)
            cCypress5b5n450k24_24 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
            priceCypress5b5n450k24 (by omega) (by decide) feeCypress5b5n450k24 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*6; omega)
          cCypress5b5n450k25_25 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
          priceCypress5b5n450k25 (by omega) (by decide) feeCypress5b5n450k25 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*6; omega)
        cCypress5b5n450k26_26 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
        priceCypress5b5n450k26 (by omega) (by decide) feeCypress5b5n450k26 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : B.card < 29
    · by_cases h4 : B.card < 28
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*6; omega)
          cCypress5b5n450k27_27 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
          priceCypress5b5n450k27 (by omega) (by decide) feeCypress5b5n450k27 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*28 < B.card*6; omega)
        cCypress5b5n450k28_28 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
        priceCypress5b5n450k28 (by omega) (by decide) feeCypress5b5n450k28 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*29 < B.card*6; omega)
      cCypress4b5n450k29_29 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
      priceCypress4b5n450k29 (by omega) (by decide) feeCypress4b5n450k29 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h2 : B.card < 33
  · by_cases h3 : B.card < 32
    · by_cases h4 : B.card < 31
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*6; omega)
          cCypress4b5n450k30_30 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
          priceCypress4b5n450k30 (by omega) (by decide) feeCypress4b5n450k30 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*31 < B.card*6; omega)
        cCypress4b5n450k31_31 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
        priceCypress4b5n450k31 (by omega) (by decide) feeCypress4b5n450k31 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*32 < B.card*6; omega)
      cCypress4b5n450k32_32 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
      priceCypress4b5n450k32 (by omega) (by decide) feeCypress4b5n450k32 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h3 : B.card < 34
  · exact r.mangrove h (by omega) (by omega) (by change Y.card*33 < B.card*6; omega)
      cCypress4b5n450k33_33 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
      priceCypress4b5n450k33 (by omega) (by decide) feeCypress4b5n450k33 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h4 : Y.card < 5
  · exact r.mangrove h (by omega) (by omega) (by change Y.card*34 < B.card*5; omega)
      cCypress4b4n450k34_34 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
      priceCypress4b4n450k34 (by omega) (by decide) feeCypress4b4n450k34 (by decide) (by omega) (by omega) (by decide) (by omega)
  exact r.mangrove h (by omega) (by omega) (by change Y.card*34 < B.card*6; omega)
    cCypress5b5n450k34_34 (by decide) (by decide) (by change 450 ≤ n; omega) (by change n ≤ 499; omega)
    priceCypress5b5n450k34 (by omega) (by decide) feeCypress5b5n450k34 (by decide) (by omega) (by omega) (by decide) (by omega)
end WorstPoint
end
end Conjectures.Erdos272
