module

public import Conjectures.Erdos272.BanyanPrice0
public import Conjectures.Erdos272.BanyanPrice1
public import Conjectures.Erdos272.BanyanPrice2
public import Conjectures.Erdos272.BanyanPrice3
public import Conjectures.Erdos272.BanyanPrice4
public import Conjectures.Erdos272.BanyanPrice5
public import Conjectures.Erdos272.CoveTableMangrove6b6n575k10
public import Conjectures.Erdos272.CoveTableMangrove6b6n575k11
public import Conjectures.Erdos272.CoveTableMangrove6b7n575k12
public import Conjectures.Erdos272.CoveTableMangrove6b8n575k13
public import Conjectures.Erdos272.CoveTableMangrove6b8n575k14
public import Conjectures.Erdos272.CoveTableMangrove6b9n575k15
public import Conjectures.Erdos272.CoveTableMangrove6b9n575k16
public import Conjectures.Erdos272.CoveTableMangrove6b9n575k17
public import Conjectures.Erdos272.CoveTableMangrove6b9n575k18
public import Conjectures.Erdos272.CoveTableMangrove6b9n575k19
public import Conjectures.Erdos272.CoveTableMangrove6b9n575k20
public import Conjectures.Erdos272.CoveTableMangrove6b10n575k21
public import Conjectures.Erdos272.CoveTableMangrove6b10n575k22
public import Conjectures.Erdos272.CoveTableMangrove6b8n575k23
public import Conjectures.Erdos272.CoveTableMangrove9b11n575k23
public import Conjectures.Erdos272.CoveTableMangrove6b8n575k24
public import Conjectures.Erdos272.CoveTableMangrove9b11n575k24
public import Conjectures.Erdos272.CoveTableMangrove6b6n575k25
public import Conjectures.Erdos272.CoveTableMangrove7b11n575k25
public import Conjectures.Erdos272.CoveTableMangrove12b12n575k25
public import Conjectures.Erdos272.CoveTableMangrove6b8n590k25
public import Conjectures.Erdos272.CoveTableMangrove9b12n590k25
public import Conjectures.Erdos272.CoveTableMangrove6b8n604k25
public import Conjectures.Erdos272.CoveTableMangrove9b12n604k25
public import Conjectures.Erdos272.CoveTableMangrove6b6n575k26
public import Conjectures.Erdos272.CoveTableMangrove7b11n575k26
public import Conjectures.Erdos272.CoveTableMangrove12b12n575k26
public import Conjectures.Erdos272.CoveTableMangrove6b7n604k26
public import Conjectures.Erdos272.CoveTableMangrove8b12n604k26
public import Conjectures.Erdos272.CoveTableMangrove6b10n575k27
public import Conjectures.Erdos272.CoveTableMangrove11b12n575k27
public import Conjectures.Erdos272.CoveTableMangrove13b13n575k27
public import Conjectures.Erdos272.CoveTableMangrove6b9n604k27
public import Conjectures.Erdos272.CoveTableMangrove10b13n604k27
public import Conjectures.Erdos272.CoveTableMangrove6b10n575k28
public import Conjectures.Erdos272.CoveTableMangrove11b13n575k28
public import Conjectures.Erdos272.CoveTableMangrove6b7n604k28
public import Conjectures.Erdos272.CoveTableMangrove8b13n604k28
public import Conjectures.Erdos272.CoveTableMangrove6b6n575k29
public import Conjectures.Erdos272.CoveTableMangrove7b11n575k29
public import Conjectures.Erdos272.CoveTableMangrove12b14n575k29
public import Conjectures.Erdos272.CoveTableMangrove6b10n575k30
public import Conjectures.Erdos272.CoveTableMangrove11b16n575k30
public import Conjectures.Erdos272.CoveTableMangrove17b18n575k30
public import Conjectures.Erdos272.CoveTableMangrove6b7n604k30
public import Conjectures.Erdos272.CoveTableMangrove8b16n604k30
public import Conjectures.Erdos272.CoveTableMangrove6b6n575k31
public import Conjectures.Erdos272.CoveTableMangrove7b11n575k31
public import Conjectures.Erdos272.CoveTableMangrove12b19n575k31
public import Conjectures.Erdos272.CoveTableMangrove6b8n575k32
public import Conjectures.Erdos272.CoveTableMangrove9b19n575k32
public import Conjectures.Erdos272.CoveTableMangrove6b20n575k33
public import Conjectures.Erdos272.CoveTableMangrove6b21n575k34
public import Conjectures.Erdos272.CoveTableMangrove6b21n575k35
public import Conjectures.Erdos272.CoveTableMangrove6b22n575k36
public import Conjectures.Erdos272.CoveTableMangrove6b23n579k37
public import Conjectures.Erdos272.CoveTableMangrove6b23n594k38
public import Conjectures.Erdos272.CoveTableMangrove6b24n610k39
public import Conjectures.Erdos272.CoveTableMangrove6b24n625k40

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
theorem Second.banyan575 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 575 ≤ n) (hM : n ≤ 631) (hl : Y.card*8 < B.card*5)
    (hs : 10000*B.card ≤ 640*n) (hk : 6 ≤ Y.card)
    (he : ¬(10 ≤ Y.card ∧ Y.card ≤ 18 ∧ B.card ≤ 29 ∧ B.card ≤ 2*Y.card)) : F.card ≤ szabo n := by
  by_cases h0 : B.card < 26
  · by_cases h1 : B.card < 18
    · by_cases h2 : B.card < 14
      · by_cases h3 : B.card < 12
        · by_cases h4 : B.card < 11
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*10 < B.card*7; omega)
              cMangrove6b6n575k10_10 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
              priceMangrove6b6n575k10 (by omega) (by decide) feeMangrove6b6n575k10 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*11 < B.card*7; omega)
            cMangrove6b6n575k11_11 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
            priceMangrove6b6n575k11 (by omega) (by decide) feeMangrove6b6n575k11 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h4 : B.card < 13
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*12 < B.card*8; omega)
            cMangrove6b7n575k12_12 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
            priceMangrove6b7n575k12 (by omega) (by decide) feeMangrove6b7n575k12 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*13 < B.card*9; omega)
          cMangrove6b8n575k13_13 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove6b8n575k13 (by omega) (by decide) feeMangrove6b8n575k13 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h3 : B.card < 16
      · by_cases h4 : B.card < 15
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*14 < B.card*9; omega)
            cMangrove6b8n575k14_14 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
            priceMangrove6b8n575k14 (by omega) (by decide) feeMangrove6b8n575k14 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*15 < B.card*10; omega)
          cMangrove6b9n575k15_15 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove6b9n575k15 (by omega) (by decide) feeMangrove6b9n575k15 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h4 : B.card < 17
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*16 < B.card*10; omega)
          cMangrove6b9n575k16_16 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove6b9n575k16 (by omega) (by decide) feeMangrove6b9n575k16 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*17 < B.card*10; omega)
        cMangrove6b9n575k17_17 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
        priceMangrove6b9n575k17 (by omega) (by decide) feeMangrove6b9n575k17 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h2 : B.card < 22
    · by_cases h3 : B.card < 20
      · by_cases h4 : B.card < 19
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*18 < B.card*10; omega)
            cMangrove6b9n575k18_18 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
            priceMangrove6b9n575k18 (by omega) (by decide) feeMangrove6b9n575k18 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*10; omega)
          cMangrove6b9n575k19_19 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove6b9n575k19 (by omega) (by decide) feeMangrove6b9n575k19 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h4 : B.card < 21
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*10; omega)
          cMangrove6b9n575k20_20 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove6b9n575k20 (by omega) (by decide) feeMangrove6b9n575k20 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*21 < B.card*11; omega)
        cMangrove6b10n575k21_21 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
        priceMangrove6b10n575k21 (by omega) (by decide) feeMangrove6b10n575k21 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : B.card < 24
    · by_cases h4 : B.card < 23
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*22 < B.card*11; omega)
          cMangrove6b10n575k22_22 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove6b10n575k22 (by omega) (by decide) feeMangrove6b10n575k22 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h5 : Y.card < 9
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*23 < B.card*9; omega)
          cMangrove6b8n575k23_23 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove6b8n575k23 (by omega) (by decide) feeMangrove6b8n575k23 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*23 < B.card*12; omega)
        cMangrove9b11n575k23_23 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
        priceMangrove9b11n575k23 (by omega) (by decide) feeMangrove9b11n575k23 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : B.card < 25
    · by_cases h5 : Y.card < 9
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*24 < B.card*9; omega)
          cMangrove6b8n575k24_24 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove6b8n575k24 (by omega) (by decide) feeMangrove6b8n575k24 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*24 < B.card*12; omega)
        cMangrove9b11n575k24_24 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
        priceMangrove9b11n575k24 (by omega) (by decide) feeMangrove9b11n575k24 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h5 : n < 604
    · by_cases h6 : n < 590
      · by_cases h7 : Y.card < 12
        · by_cases h8 : Y.card < 7
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*7; omega)
              cMangrove6b6n575k25_25 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 589; omega)
              priceMangrove6b6n575k25 (by omega) (by decide) feeMangrove6b6n575k25 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*12; omega)
            cMangrove7b11n575k25_25 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 589; omega)
            priceMangrove7b11n575k25 (by omega) (by decide) feeMangrove7b11n575k25 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*13; omega)
          cMangrove12b12n575k25_25 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 589; omega)
          priceMangrove12b12n575k25 (by omega) (by decide) feeMangrove12b12n575k25 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h7 : Y.card < 9
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*9; omega)
          cMangrove6b8n590k25_25 (by decide) (by decide) (by change 590 ≤ n; omega) (by change n ≤ 603; omega)
          priceMangrove6b8n590k25 (by omega) (by decide) feeMangrove6b8n590k25 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*13; omega)
        cMangrove9b12n590k25_25 (by decide) (by decide) (by change 590 ≤ n; omega) (by change n ≤ 603; omega)
        priceMangrove9b12n590k25 (by omega) (by decide) feeMangrove9b12n590k25 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h6 : Y.card < 9
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*9; omega)
        cMangrove6b8n604k25_25 (by decide) (by decide) (by change 604 ≤ n; omega) (by change n ≤ 631; omega)
        priceMangrove6b8n604k25 (by omega) (by decide) feeMangrove6b8n604k25 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*13; omega)
      cMangrove9b12n604k25_25 (by decide) (by decide) (by change 604 ≤ n; omega) (by change n ≤ 631; omega)
      priceMangrove9b12n604k25 (by omega) (by decide) feeMangrove9b12n604k25 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h1 : B.card < 34
  · by_cases h2 : B.card < 30
    · by_cases h3 : B.card < 28
      · by_cases h4 : B.card < 27
        · by_cases h5 : n < 604
          · by_cases h6 : Y.card < 12
            · by_cases h7 : Y.card < 7
              · exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*7; omega)
                  cMangrove6b6n575k26_26 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 603; omega)
                  priceMangrove6b6n575k26 (by omega) (by decide) feeMangrove6b6n575k26 (by decide) (by omega) (by omega) (by decide) (by omega)
              exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*12; omega)
                cMangrove7b11n575k26_26 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 603; omega)
                priceMangrove7b11n575k26 (by omega) (by decide) feeMangrove7b11n575k26 (by decide) (by omega) (by omega) (by decide) (by omega)
            exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*13; omega)
              cMangrove12b12n575k26_26 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 603; omega)
              priceMangrove12b12n575k26 (by omega) (by decide) feeMangrove12b12n575k26 (by decide) (by omega) (by omega) (by decide) (by omega)
          by_cases h6 : Y.card < 8
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*8; omega)
              cMangrove6b7n604k26_26 (by decide) (by decide) (by change 604 ≤ n; omega) (by change n ≤ 631; omega)
              priceMangrove6b7n604k26 (by omega) (by decide) feeMangrove6b7n604k26 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*13; omega)
            cMangrove8b12n604k26_26 (by decide) (by decide) (by change 604 ≤ n; omega) (by change n ≤ 631; omega)
            priceMangrove8b12n604k26 (by omega) (by decide) feeMangrove8b12n604k26 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h5 : n < 604
        · by_cases h6 : Y.card < 13
          · by_cases h7 : Y.card < 11
            · exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*11; omega)
                cMangrove6b10n575k27_27 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 603; omega)
                priceMangrove6b10n575k27 (by omega) (by decide) feeMangrove6b10n575k27 (by decide) (by omega) (by omega) (by decide) (by omega)
            exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*13; omega)
              cMangrove11b12n575k27_27 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 603; omega)
              priceMangrove11b12n575k27 (by omega) (by decide) feeMangrove11b12n575k27 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*14; omega)
            cMangrove13b13n575k27_27 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 603; omega)
            priceMangrove13b13n575k27 (by omega) (by decide) feeMangrove13b13n575k27 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h6 : Y.card < 10
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*10; omega)
            cMangrove6b9n604k27_27 (by decide) (by decide) (by change 604 ≤ n; omega) (by change n ≤ 631; omega)
            priceMangrove6b9n604k27 (by omega) (by decide) feeMangrove6b9n604k27 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*14; omega)
          cMangrove10b13n604k27_27 (by decide) (by decide) (by change 604 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove10b13n604k27 (by omega) (by decide) feeMangrove10b13n604k27 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h4 : B.card < 29
      · by_cases h5 : n < 604
        · by_cases h6 : Y.card < 11
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*28 < B.card*11; omega)
              cMangrove6b10n575k28_28 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 603; omega)
              priceMangrove6b10n575k28 (by omega) (by decide) feeMangrove6b10n575k28 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*28 < B.card*14; omega)
            cMangrove11b13n575k28_28 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 603; omega)
            priceMangrove11b13n575k28 (by omega) (by decide) feeMangrove11b13n575k28 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h6 : Y.card < 8
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*28 < B.card*8; omega)
            cMangrove6b7n604k28_28 (by decide) (by decide) (by change 604 ≤ n; omega) (by change n ≤ 631; omega)
            priceMangrove6b7n604k28 (by omega) (by decide) feeMangrove6b7n604k28 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*28 < B.card*14; omega)
          cMangrove8b13n604k28_28 (by decide) (by decide) (by change 604 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove8b13n604k28 (by omega) (by decide) feeMangrove8b13n604k28 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h5 : Y.card < 12
      · by_cases h6 : Y.card < 7
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*29 < B.card*7; omega)
            cMangrove6b6n575k29_29 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
            priceMangrove6b6n575k29 (by omega) (by decide) feeMangrove6b6n575k29 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*29 < B.card*12; omega)
          cMangrove7b11n575k29_29 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove7b11n575k29 (by omega) (by decide) feeMangrove7b11n575k29 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*29 < B.card*15; omega)
        cMangrove12b14n575k29_29 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
        priceMangrove12b14n575k29 (by omega) (by decide) feeMangrove12b14n575k29 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : B.card < 32
    · by_cases h4 : B.card < 31
      · by_cases h5 : Y.card < 17
        · by_cases h6 : n < 604
          · by_cases h7 : Y.card < 11
            · exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*11; omega)
                cMangrove6b10n575k30_30 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 603; omega)
                priceMangrove6b10n575k30 (by omega) (by decide) feeMangrove6b10n575k30 (by decide) (by omega) (by omega) (by decide) (by omega)
            exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*17; omega)
              cMangrove11b16n575k30_30 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 603; omega)
              priceMangrove11b16n575k30 (by omega) (by decide) feeMangrove11b16n575k30 (by decide) (by omega) (by omega) (by decide) (by omega)
          by_cases h7 : Y.card < 8
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*8; omega)
              cMangrove6b7n604k30_30 (by decide) (by decide) (by change 604 ≤ n; omega) (by change n ≤ 631; omega)
              priceMangrove6b7n604k30 (by omega) (by decide) feeMangrove6b7n604k30 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*17; omega)
            cMangrove8b16n604k30_30 (by decide) (by decide) (by change 604 ≤ n; omega) (by change n ≤ 631; omega)
            priceMangrove8b16n604k30 (by omega) (by decide) feeMangrove8b16n604k30 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*19; omega)
          cMangrove17b18n575k30_30 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove17b18n575k30 (by omega) (by decide) feeMangrove17b18n575k30 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h5 : Y.card < 12
      · by_cases h6 : Y.card < 7
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*31 < B.card*7; omega)
            cMangrove6b6n575k31_31 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
            priceMangrove6b6n575k31 (by omega) (by decide) feeMangrove6b6n575k31 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*31 < B.card*12; omega)
          cMangrove7b11n575k31_31 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove7b11n575k31 (by omega) (by decide) feeMangrove7b11n575k31 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*31 < B.card*20; omega)
        cMangrove12b19n575k31_31 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
        priceMangrove12b19n575k31 (by omega) (by decide) feeMangrove12b19n575k31 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : B.card < 33
    · by_cases h5 : Y.card < 9
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*32 < B.card*9; omega)
          cMangrove6b8n575k32_32 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove6b8n575k32 (by omega) (by decide) feeMangrove6b8n575k32 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*32 < B.card*20; omega)
        cMangrove9b19n575k32_32 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
        priceMangrove9b19n575k32 (by omega) (by decide) feeMangrove9b19n575k32 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*33 < B.card*21; omega)
      cMangrove6b20n575k33_33 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
      priceMangrove6b20n575k33 (by omega) (by decide) feeMangrove6b20n575k33 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h2 : B.card < 38
  · by_cases h3 : B.card < 36
    · by_cases h4 : B.card < 35
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*34 < B.card*22; omega)
          cMangrove6b21n575k34_34 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceMangrove6b21n575k34 (by omega) (by decide) feeMangrove6b21n575k34 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*35 < B.card*22; omega)
        cMangrove6b21n575k35_35 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
        priceMangrove6b21n575k35 (by omega) (by decide) feeMangrove6b21n575k35 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : B.card < 37
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*36 < B.card*23; omega)
        cMangrove6b22n575k36_36 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
        priceMangrove6b22n575k36 (by omega) (by decide) feeMangrove6b22n575k36 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*24; omega)
      cMangrove6b23n579k37_37 (by decide) (by decide) (by change 579 ≤ n; omega) (by change n ≤ 631; omega)
      priceMangrove6b23n579k37 (by omega) (by decide) feeMangrove6b23n579k37 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h3 : B.card < 40
  · by_cases h4 : B.card < 39
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*24; omega)
        cMangrove6b23n594k38_38 (by decide) (by decide) (by change 594 ≤ n; omega) (by change n ≤ 631; omega)
        priceMangrove6b23n594k38 (by omega) (by decide) feeMangrove6b23n594k38 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*39 < B.card*25; omega)
      cMangrove6b24n610k39_39 (by decide) (by decide) (by change 610 ≤ n; omega) (by change n ≤ 631; omega)
      priceMangrove6b24n610k39 (by omega) (by decide) feeMangrove6b24n610k39 (by decide) (by omega) (by omega) (by decide) (by omega)
  exact r.mangrove h (by omega) (by omega) (by change Y.card*40 < B.card*25; omega)
    cMangrove6b24n625k40_40 (by decide) (by decide) (by change 625 ≤ n; omega) (by change n ≤ 631; omega)
    priceMangrove6b24n625k40 (by omega) (by decide) feeMangrove6b24n625k40 (by decide) (by omega) (by omega) (by decide) (by omega)
end WorstPoint
end
end Conjectures.Erdos272
