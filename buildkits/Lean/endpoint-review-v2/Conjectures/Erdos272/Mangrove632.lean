module

public import Conjectures.Erdos272.MangrovePrice0
public import Conjectures.Erdos272.MangrovePrice1
public import Conjectures.Erdos272.MangrovePrice2
public import Conjectures.Erdos272.MangrovePrice3
public import Conjectures.Erdos272.MangrovePrice4
public import Conjectures.Erdos272.MangrovePrice5
public import Conjectures.Erdos272.CoveTableMangrove6b6n632k10
public import Conjectures.Erdos272.CoveTableMangrove6b6n632k11
public import Conjectures.Erdos272.CoveTableMangrove6b7n632k12
public import Conjectures.Erdos272.CoveTableMangrove6b8n632k13
public import Conjectures.Erdos272.CoveTableMangrove6b8n632k14
public import Conjectures.Erdos272.CoveTableMangrove6b9n632k15
public import Conjectures.Erdos272.CoveTableMangrove6b9n632k16
public import Conjectures.Erdos272.CoveTableMangrove6b10n632k17
public import Conjectures.Erdos272.CoveTableMangrove6b11n632k18
public import Conjectures.Erdos272.CoveTableMangrove6b11n632k19
public import Conjectures.Erdos272.CoveTableMangrove6b9n632k20
public import Conjectures.Erdos272.CoveTableMangrove10b12n632k20
public import Conjectures.Erdos272.CoveTableMangrove6b11n632k21
public import Conjectures.Erdos272.CoveTableMangrove6b7n632k22
public import Conjectures.Erdos272.CoveTableMangrove8b12n632k22
public import Conjectures.Erdos272.CoveTableMangrove6b6n632k23
public import Conjectures.Erdos272.CoveTableMangrove7b12n632k23
public import Conjectures.Erdos272.CoveTableMangrove13b13n632k23
public import Conjectures.Erdos272.CoveTableMangrove6b9n661k23
public import Conjectures.Erdos272.CoveTableMangrove10b13n661k23
public import Conjectures.Erdos272.CoveTableMangrove6b11n632k24
public import Conjectures.Erdos272.CoveTableMangrove12b13n632k24
public import Conjectures.Erdos272.CoveTableMangrove6b8n661k24
public import Conjectures.Erdos272.CoveTableMangrove9b13n661k24
public import Conjectures.Erdos272.CoveTableMangrove6b9n632k25
public import Conjectures.Erdos272.CoveTableMangrove10b13n632k25
public import Conjectures.Erdos272.CoveTableMangrove14b14n632k25
public import Conjectures.Erdos272.CoveTableMangrove6b11n647k25
public import Conjectures.Erdos272.CoveTableMangrove12b14n647k25
public import Conjectures.Erdos272.CoveTableMangrove6b12n661k25
public import Conjectures.Erdos272.CoveTableMangrove13b14n661k25
public import Conjectures.Erdos272.CoveTableMangrove6b11n632k26
public import Conjectures.Erdos272.CoveTableMangrove12b14n632k26
public import Conjectures.Erdos272.CoveTableMangrove6b9n661k26
public import Conjectures.Erdos272.CoveTableMangrove10b14n661k26
public import Conjectures.Erdos272.CoveTableMangrove6b9n632k27
public import Conjectures.Erdos272.CoveTableMangrove10b13n632k27
public import Conjectures.Erdos272.CoveTableMangrove14b15n632k27
public import Conjectures.Erdos272.CoveTableMangrove6b10n632k28
public import Conjectures.Erdos272.CoveTableMangrove11b15n632k28
public import Conjectures.Erdos272.CoveTableMangrove18b18n632k29
public import Conjectures.Erdos272.CoveTableMangrove6b7n632k29
public import Conjectures.Erdos272.CoveTableMangrove8b16n632k29
public import Conjectures.Erdos272.CoveTableMangrove18b18n661k29
public import Conjectures.Erdos272.CoveTableMangrove6b13n632k30
public import Conjectures.Erdos272.CoveTableMangrove14b18n632k30
public import Conjectures.Erdos272.CoveTableMangrove6b8n632k31
public import Conjectures.Erdos272.CoveTableMangrove9b19n632k31
public import Conjectures.Erdos272.CoveTableMangrove6b19n632k32
public import Conjectures.Erdos272.CoveTableMangrove6b20n632k33
public import Conjectures.Erdos272.CoveTableMangrove6b21n632k34
public import Conjectures.Erdos272.CoveTableMangrove6b21n632k35
public import Conjectures.Erdos272.CoveTableMangrove6b22n632k36
public import Conjectures.Erdos272.CoveTableMangrove6b23n632k37
public import Conjectures.Erdos272.CoveTableMangrove6b23n632k38
public import Conjectures.Erdos272.CoveTableMangrove6b24n632k39
public import Conjectures.Erdos272.CoveTableMangrove6b24n632k40
public import Conjectures.Erdos272.CoveTableMangrove6b25n646k41
public import Conjectures.Erdos272.CoveTableMangrove6b26n662k42
public import Conjectures.Erdos272.CoveTableMangrove6b26n678k43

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
theorem Second.mangrove632 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 632 ≤ n) (hM : n ≤ 689) (hl : Y.card*8 < B.card*5)
    (hs : 10000*B.card ≤ 635*n) (hk : 6 ≤ Y.card)
    (he : ¬(12 ≤ Y.card ∧ Y.card ≤ 17 ∧ B.card*4 ≤ Y.card*7)) : F.card ≤ szabo n := by
  by_cases h0 : B.card < 27
  · by_cases h1 : B.card < 18
    · by_cases h2 : B.card < 14
      · by_cases h3 : B.card < 12
        · by_cases h4 : B.card < 11
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*10 < B.card*7; omega)
              cMangrove6b6n632k10_10 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
              priceMangrove6b6n632k10 (by omega) (by decide) feeMangrove6b6n632k10 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*11 < B.card*7; omega)
            cMangrove6b6n632k11_11 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
            priceMangrove6b6n632k11 (by omega) (by decide) feeMangrove6b6n632k11 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h4 : B.card < 13
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*12 < B.card*8; omega)
            cMangrove6b7n632k12_12 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
            priceMangrove6b7n632k12 (by omega) (by decide) feeMangrove6b7n632k12 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*13 < B.card*9; omega)
          cMangrove6b8n632k13_13 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove6b8n632k13 (by omega) (by decide) feeMangrove6b8n632k13 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h3 : B.card < 16
      · by_cases h4 : B.card < 15
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*14 < B.card*9; omega)
            cMangrove6b8n632k14_14 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
            priceMangrove6b8n632k14 (by omega) (by decide) feeMangrove6b8n632k14 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*15 < B.card*10; omega)
          cMangrove6b9n632k15_15 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove6b9n632k15 (by omega) (by decide) feeMangrove6b9n632k15 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h4 : B.card < 17
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*16 < B.card*10; omega)
          cMangrove6b9n632k16_16 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove6b9n632k16 (by omega) (by decide) feeMangrove6b9n632k16 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*17 < B.card*11; omega)
        cMangrove6b10n632k17_17 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove6b10n632k17 (by omega) (by decide) feeMangrove6b10n632k17 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h2 : B.card < 22
    · by_cases h3 : B.card < 20
      · by_cases h4 : B.card < 19
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*18 < B.card*12; omega)
            cMangrove6b11n632k18_18 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
            priceMangrove6b11n632k18 (by omega) (by decide) feeMangrove6b11n632k18 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*12; omega)
          cMangrove6b11n632k19_19 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove6b11n632k19 (by omega) (by decide) feeMangrove6b11n632k19 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h4 : B.card < 21
      · by_cases h5 : Y.card < 10
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*10; omega)
            cMangrove6b9n632k20_20 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
            priceMangrove6b9n632k20 (by omega) (by decide) feeMangrove6b9n632k20 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*13; omega)
          cMangrove10b12n632k20_20 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove10b12n632k20 (by omega) (by decide) feeMangrove10b12n632k20 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*21 < B.card*12; omega)
        cMangrove6b11n632k21_21 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove6b11n632k21 (by omega) (by decide) feeMangrove6b11n632k21 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : B.card < 24
    · by_cases h4 : B.card < 23
      · by_cases h5 : Y.card < 8
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*22 < B.card*8; omega)
            cMangrove6b7n632k22_22 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
            priceMangrove6b7n632k22 (by omega) (by decide) feeMangrove6b7n632k22 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*22 < B.card*13; omega)
          cMangrove8b12n632k22_22 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove8b12n632k22 (by omega) (by decide) feeMangrove8b12n632k22 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h5 : n < 661
      · by_cases h6 : Y.card < 7
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*23 < B.card*7; omega)
            cMangrove6b6n632k23_23 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 660; omega)
            priceMangrove6b6n632k23 (by omega) (by decide) feeMangrove6b6n632k23 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h7 : Y.card < 13
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*23 < B.card*13; omega)
            cMangrove7b12n632k23_23 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 660; omega)
            priceMangrove7b12n632k23 (by omega) (by decide) feeMangrove7b12n632k23 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*23 < B.card*14; omega)
          cMangrove13b13n632k23_23 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 660; omega)
          priceMangrove13b13n632k23 (by omega) (by decide) feeMangrove13b13n632k23 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h6 : Y.card < 10
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*23 < B.card*10; omega)
          cMangrove6b9n661k23_23 (by decide) (by decide) (by change 661 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove6b9n661k23 (by omega) (by decide) feeMangrove6b9n661k23 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*23 < B.card*14; omega)
        cMangrove10b13n661k23_23 (by decide) (by decide) (by change 661 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove10b13n661k23 (by omega) (by decide) feeMangrove10b13n661k23 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : B.card < 25
    · by_cases h5 : n < 661
      · by_cases h6 : Y.card < 12
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*24 < B.card*12; omega)
            cMangrove6b11n632k24_24 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 660; omega)
            priceMangrove6b11n632k24 (by omega) (by decide) feeMangrove6b11n632k24 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*24 < B.card*14; omega)
          cMangrove12b13n632k24_24 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 660; omega)
          priceMangrove12b13n632k24 (by omega) (by decide) feeMangrove12b13n632k24 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h6 : Y.card < 9
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*24 < B.card*9; omega)
          cMangrove6b8n661k24_24 (by decide) (by decide) (by change 661 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove6b8n661k24 (by omega) (by decide) feeMangrove6b8n661k24 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*24 < B.card*14; omega)
        cMangrove9b13n661k24_24 (by decide) (by decide) (by change 661 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove9b13n661k24 (by omega) (by decide) feeMangrove9b13n661k24 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h5 : B.card < 26
    · by_cases h6 : n < 647
      · by_cases h7 : Y.card < 10
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*10; omega)
            cMangrove6b9n632k25_25 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 646; omega)
            priceMangrove6b9n632k25 (by omega) (by decide) feeMangrove6b9n632k25 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h8 : Y.card < 14
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*14; omega)
            cMangrove10b13n632k25_25 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 646; omega)
            priceMangrove10b13n632k25 (by omega) (by decide) feeMangrove10b13n632k25 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*15; omega)
          cMangrove14b14n632k25_25 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 646; omega)
          priceMangrove14b14n632k25 (by omega) (by decide) feeMangrove14b14n632k25 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h7 : n < 661
      · by_cases h8 : Y.card < 12
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*12; omega)
            cMangrove6b11n647k25_25 (by decide) (by decide) (by change 647 ≤ n; omega) (by change n ≤ 660; omega)
            priceMangrove6b11n647k25 (by omega) (by decide) feeMangrove6b11n647k25 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*15; omega)
          cMangrove12b14n647k25_25 (by decide) (by decide) (by change 647 ≤ n; omega) (by change n ≤ 660; omega)
          priceMangrove12b14n647k25 (by omega) (by decide) feeMangrove12b14n647k25 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h8 : Y.card < 13
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*13; omega)
          cMangrove6b12n661k25_25 (by decide) (by decide) (by change 661 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove6b12n661k25 (by omega) (by decide) feeMangrove6b12n661k25 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*25 < B.card*15; omega)
        cMangrove13b14n661k25_25 (by decide) (by decide) (by change 661 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove13b14n661k25 (by omega) (by decide) feeMangrove13b14n661k25 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h6 : n < 661
    · by_cases h7 : Y.card < 12
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*12; omega)
          cMangrove6b11n632k26_26 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 660; omega)
          priceMangrove6b11n632k26 (by omega) (by decide) feeMangrove6b11n632k26 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*15; omega)
        cMangrove12b14n632k26_26 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 660; omega)
        priceMangrove12b14n632k26 (by omega) (by decide) feeMangrove12b14n632k26 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h7 : Y.card < 10
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*10; omega)
        cMangrove6b9n661k26_26 (by decide) (by decide) (by change 661 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove6b9n661k26 (by omega) (by decide) feeMangrove6b9n661k26 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*26 < B.card*15; omega)
      cMangrove10b14n661k26_26 (by decide) (by decide) (by change 661 ≤ n; omega) (by change n ≤ 689; omega)
      priceMangrove10b14n661k26 (by omega) (by decide) feeMangrove10b14n661k26 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h1 : B.card < 35
  · by_cases h2 : B.card < 31
    · by_cases h3 : B.card < 29
      · by_cases h4 : B.card < 28
        · by_cases h5 : Y.card < 10
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*10; omega)
              cMangrove6b9n632k27_27 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
              priceMangrove6b9n632k27 (by omega) (by decide) feeMangrove6b9n632k27 (by decide) (by omega) (by omega) (by decide) (by omega)
          by_cases h6 : Y.card < 14
          · exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*14; omega)
              cMangrove10b13n632k27_27 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
              priceMangrove10b13n632k27 (by omega) (by decide) feeMangrove10b13n632k27 (by decide) (by omega) (by omega) (by decide) (by omega)
          exact r.mangrove h (by omega) (by omega) (by change Y.card*27 < B.card*16; omega)
            cMangrove14b15n632k27_27 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
            priceMangrove14b15n632k27 (by omega) (by decide) feeMangrove14b15n632k27 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h5 : Y.card < 11
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*28 < B.card*11; omega)
            cMangrove6b10n632k28_28 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
            priceMangrove6b10n632k28 (by omega) (by decide) feeMangrove6b10n632k28 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*28 < B.card*16; omega)
          cMangrove11b15n632k28_28 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove11b15n632k28 (by omega) (by decide) feeMangrove11b15n632k28 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h4 : B.card < 30
      · by_cases h5 : Y.card < 8
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*29 < B.card*8; omega)
            cMangrove6b7n632k29_29 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
            priceMangrove6b7n632k29 (by omega) (by decide) feeMangrove6b7n632k29 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h6 : Y.card < 18
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*29 < B.card*17; omega)
            cMangrove8b16n632k29_29 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
            priceMangrove8b16n632k29 (by omega) (by decide) feeMangrove8b16n632k29 (by decide) (by omega) (by omega) (by decide) (by omega)
        by_cases h7 : n < 661
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*29 < B.card*19; omega)
            cMangrove18b18n632k29_29 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 660; omega)
            priceMangrove18b18n632k29 (by omega) (by decide) feeMangrove18b18n632k29 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*29 < B.card*19; omega)
          cMangrove18b18n661k29_29 (by decide) (by decide) (by change 661 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove18b18n661k29 (by omega) (by decide) feeMangrove18b18n661k29 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h5 : Y.card < 14
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*14; omega)
          cMangrove6b13n632k30_30 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove6b13n632k30 (by omega) (by decide) feeMangrove6b13n632k30 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*19; omega)
        cMangrove14b18n632k30_30 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove14b18n632k30 (by omega) (by decide) feeMangrove14b18n632k30 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : B.card < 33
    · by_cases h4 : B.card < 32
      · by_cases h5 : Y.card < 9
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*31 < B.card*9; omega)
            cMangrove6b8n632k31_31 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
            priceMangrove6b8n632k31 (by omega) (by decide) feeMangrove6b8n632k31 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*31 < B.card*20; omega)
          cMangrove9b19n632k31_31 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove9b19n632k31 (by omega) (by decide) feeMangrove9b19n632k31 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*32 < B.card*20; omega)
        cMangrove6b19n632k32_32 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove6b19n632k32 (by omega) (by decide) feeMangrove6b19n632k32 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : B.card < 34
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*33 < B.card*21; omega)
        cMangrove6b20n632k33_33 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove6b20n632k33 (by omega) (by decide) feeMangrove6b20n632k33 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*34 < B.card*22; omega)
      cMangrove6b21n632k34_34 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
      priceMangrove6b21n632k34 (by omega) (by decide) feeMangrove6b21n632k34 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h2 : B.card < 39
  · by_cases h3 : B.card < 37
    · by_cases h4 : B.card < 36
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*35 < B.card*22; omega)
          cMangrove6b21n632k35_35 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
          priceMangrove6b21n632k35 (by omega) (by decide) feeMangrove6b21n632k35 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*36 < B.card*23; omega)
        cMangrove6b22n632k36_36 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove6b22n632k36 (by omega) (by decide) feeMangrove6b22n632k36 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h4 : B.card < 38
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*24; omega)
        cMangrove6b23n632k37_37 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove6b23n632k37 (by omega) (by decide) feeMangrove6b23n632k37 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*24; omega)
      cMangrove6b23n632k38_38 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
      priceMangrove6b23n632k38 (by omega) (by decide) feeMangrove6b23n632k38 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h3 : B.card < 41
  · by_cases h4 : B.card < 40
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*39 < B.card*25; omega)
        cMangrove6b24n632k39_39 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
        priceMangrove6b24n632k39 (by omega) (by decide) feeMangrove6b24n632k39 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*40 < B.card*25; omega)
      cMangrove6b24n632k40_40 (by decide) (by decide) (by change 632 ≤ n; omega) (by change n ≤ 689; omega)
      priceMangrove6b24n632k40 (by omega) (by decide) feeMangrove6b24n632k40 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h4 : B.card < 42
  · exact r.mangrove h (by omega) (by omega) (by change Y.card*41 < B.card*26; omega)
      cMangrove6b25n646k41_41 (by decide) (by decide) (by change 646 ≤ n; omega) (by change n ≤ 689; omega)
      priceMangrove6b25n646k41 (by omega) (by decide) feeMangrove6b25n646k41 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h5 : B.card < 43
  · exact r.mangrove h (by omega) (by omega) (by change Y.card*42 < B.card*27; omega)
      cMangrove6b26n662k42_42 (by decide) (by decide) (by change 662 ≤ n; omega) (by change n ≤ 689; omega)
      priceMangrove6b26n662k42 (by omega) (by decide) feeMangrove6b26n662k42 (by decide) (by omega) (by omega) (by decide) (by omega)
  exact r.mangrove h (by omega) (by omega) (by change Y.card*43 < B.card*27; omega)
    cMangrove6b26n678k43_43 (by decide) (by decide) (by change 678 ≤ n; omega) (by change n ≤ 689; omega)
    priceMangrove6b26n678k43 (by omega) (by decide) feeMangrove6b26n678k43 (by decide) (by omega) (by omega) (by decide) (by omega)
end WorstPoint
end
end Conjectures.Erdos272
