module

public import Conjectures.Erdos272.MaplePrice0
public import Conjectures.Erdos272.MaplePrice1
public import Conjectures.Erdos272.MaplePrice2
public import Conjectures.Erdos272.CoveTableMaple6b6n369k13
public import Conjectures.Erdos272.CoveTableMaple6b6n369k14
public import Conjectures.Erdos272.CoveTableMaple6b6n369k15
public import Conjectures.Erdos272.CoveTableMaple7b7n369k15
public import Conjectures.Erdos272.CoveTableMaple6b6n369k16
public import Conjectures.Erdos272.CoveTableMaple7b7n369k16
public import Conjectures.Erdos272.CoveTableMaple6b6n369k17
public import Conjectures.Erdos272.CoveTableMaple7b7n369k17
public import Conjectures.Erdos272.CoveTableMaple6b6n369k18
public import Conjectures.Erdos272.CoveTableMaple7b7n369k18
public import Conjectures.Erdos272.CoveTableMaple6b7n385k18
public import Conjectures.Erdos272.CoveTableMaple6b6n369k19
public import Conjectures.Erdos272.CoveTableMaple7b7n369k19
public import Conjectures.Erdos272.CoveTableMaple6b6n377k19
public import Conjectures.Erdos272.CoveTableMaple7b7n377k19
public import Conjectures.Erdos272.CoveTableMaple6b7n385k19
public import Conjectures.Erdos272.CoveTableMaple6b6n369k20
public import Conjectures.Erdos272.CoveTableMaple7b7n369k20
public import Conjectures.Erdos272.CoveTableMaple6b6n370k20
public import Conjectures.Erdos272.CoveTableMaple7b7n370k20
public import Conjectures.Erdos272.CoveTableMaple6b6n371k20
public import Conjectures.Erdos272.CoveTableMaple7b7n371k20
public import Conjectures.Erdos272.CoveTableMaple6b6n373k20
public import Conjectures.Erdos272.CoveTableMaple7b7n373k20
public import Conjectures.Erdos272.CoveTableMaple6b6n377k20
public import Conjectures.Erdos272.CoveTableMaple7b7n377k20
public import Conjectures.Erdos272.CoveTableMaple6b7n385k20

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
theorem Second.maple369 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 369 ≤ n) (hM : n ≤ 399) (hl : 2*Y.card < B.card)
    (hs : B.card ≤ 20) (hk : 6 ≤ Y.card) (ht : Y.card ≤ 7) : F.card ≤ szabo n := by
  by_cases h0 : B.card < 17
  · by_cases h1 : B.card < 15
    · by_cases h2 : B.card < 14
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*13 < B.card*7; omega)
          cMaple6b6n369k13_13 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 399; omega)
          priceMaple6b6n369k13 (by omega) (by decide) feeMaple6b6n369k13 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*14 < B.card*7; omega)
        cMaple6b6n369k14_14 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 399; omega)
        priceMaple6b6n369k14 (by omega) (by decide) feeMaple6b6n369k14 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h2 : B.card < 16
    · by_cases h3 : Y.card < 7
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*15 < B.card*7; omega)
          cMaple6b6n369k15_15 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 399; omega)
          priceMaple6b6n369k15 (by omega) (by decide) feeMaple6b6n369k15 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*15 < B.card*8; omega)
        cMaple7b7n369k15_15 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 399; omega)
        priceMaple7b7n369k15 (by omega) (by decide) feeMaple7b7n369k15 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : Y.card < 7
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*16 < B.card*7; omega)
        cMaple6b6n369k16_16 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 399; omega)
        priceMaple6b6n369k16 (by omega) (by decide) feeMaple6b6n369k16 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*16 < B.card*8; omega)
      cMaple7b7n369k16_16 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 399; omega)
      priceMaple7b7n369k16 (by omega) (by decide) feeMaple7b7n369k16 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h1 : B.card < 19
  · by_cases h2 : B.card < 18
    · by_cases h3 : Y.card < 7
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*17 < B.card*7; omega)
          cMaple6b6n369k17_17 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 399; omega)
          priceMaple6b6n369k17 (by omega) (by decide) feeMaple6b6n369k17 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*17 < B.card*8; omega)
        cMaple7b7n369k17_17 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 399; omega)
        priceMaple7b7n369k17 (by omega) (by decide) feeMaple7b7n369k17 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : n < 385
    · by_cases h4 : Y.card < 7
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*18 < B.card*7; omega)
          cMaple6b6n369k18_18 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 384; omega)
          priceMaple6b6n369k18 (by omega) (by decide) feeMaple6b6n369k18 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*18 < B.card*8; omega)
        cMaple7b7n369k18_18 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 384; omega)
        priceMaple7b7n369k18 (by omega) (by decide) feeMaple7b7n369k18 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*18 < B.card*8; omega)
      cMaple6b7n385k18_18 (by decide) (by decide) (by change 385 ≤ n; omega) (by change n ≤ 399; omega)
      priceMaple6b7n385k18 (by omega) (by decide) feeMaple6b7n385k18 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h2 : B.card < 20
  · by_cases h3 : n < 385
    · by_cases h4 : n < 377
      · by_cases h5 : Y.card < 7
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*7; omega)
            cMaple6b6n369k19_19 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 376; omega)
            priceMaple6b6n369k19 (by omega) (by decide) feeMaple6b6n369k19 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*8; omega)
          cMaple7b7n369k19_19 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 376; omega)
          priceMaple7b7n369k19 (by omega) (by decide) feeMaple7b7n369k19 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h5 : Y.card < 7
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*7; omega)
          cMaple6b6n377k19_19 (by decide) (by decide) (by change 377 ≤ n; omega) (by change n ≤ 384; omega)
          priceMaple6b6n377k19 (by omega) (by decide) feeMaple6b6n377k19 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*8; omega)
        cMaple7b7n377k19_19 (by decide) (by decide) (by change 377 ≤ n; omega) (by change n ≤ 384; omega)
        priceMaple7b7n377k19 (by omega) (by decide) feeMaple7b7n377k19 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*8; omega)
      cMaple6b7n385k19_19 (by decide) (by decide) (by change 385 ≤ n; omega) (by change n ≤ 399; omega)
      priceMaple6b7n385k19 (by omega) (by decide) feeMaple6b7n385k19 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h3 : n < 373
  · by_cases h4 : n < 371
    · by_cases h5 : n < 370
      · by_cases h6 : Y.card < 7
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*7; omega)
            cMaple6b6n369k20_20 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 369; omega)
            priceMaple6b6n369k20 (by omega) (by decide) feeMaple6b6n369k20 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.willow h (by omega) (by omega) (by change Y.card*20 < B.card*8; omega)
          cMaple7b7n369k20_20 (by decide) (by decide) (by change 369 ≤ n; omega) (by change n ≤ 369; omega)
          priceMaple7b7n369k20 (by omega) (by decide) feeMaple7b7n369k20 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h6 : Y.card < 7
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*7; omega)
          cMaple6b6n370k20_20 (by decide) (by decide) (by change 370 ≤ n; omega) (by change n ≤ 370; omega)
          priceMaple6b6n370k20 (by omega) (by decide) feeMaple6b6n370k20 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*8; omega)
        cMaple7b7n370k20_20 (by decide) (by decide) (by change 370 ≤ n; omega) (by change n ≤ 370; omega)
        priceMaple7b7n370k20 (by omega) (by decide) feeMaple7b7n370k20 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h5 : Y.card < 7
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*7; omega)
        cMaple6b6n371k20_20 (by decide) (by decide) (by change 371 ≤ n; omega) (by change n ≤ 372; omega)
        priceMaple6b6n371k20 (by omega) (by decide) feeMaple6b6n371k20 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*8; omega)
      cMaple7b7n371k20_20 (by decide) (by decide) (by change 371 ≤ n; omega) (by change n ≤ 372; omega)
      priceMaple7b7n371k20 (by omega) (by decide) feeMaple7b7n371k20 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h4 : n < 385
  · by_cases h5 : n < 377
    · by_cases h6 : Y.card < 7
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*7; omega)
          cMaple6b6n373k20_20 (by decide) (by decide) (by change 373 ≤ n; omega) (by change n ≤ 376; omega)
          priceMaple6b6n373k20 (by omega) (by decide) feeMaple6b6n373k20 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*8; omega)
        cMaple7b7n373k20_20 (by decide) (by decide) (by change 373 ≤ n; omega) (by change n ≤ 376; omega)
        priceMaple7b7n373k20 (by omega) (by decide) feeMaple7b7n373k20 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h6 : Y.card < 7
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*7; omega)
        cMaple6b6n377k20_20 (by decide) (by decide) (by change 377 ≤ n; omega) (by change n ≤ 384; omega)
        priceMaple6b6n377k20 (by omega) (by decide) feeMaple6b6n377k20 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*8; omega)
      cMaple7b7n377k20_20 (by decide) (by decide) (by change 377 ≤ n; omega) (by change n ≤ 384; omega)
      priceMaple7b7n377k20 (by omega) (by decide) feeMaple7b7n377k20 (by decide) (by omega) (by omega) (by decide) (by omega)
  exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*8; omega)
    cMaple6b7n385k20_20 (by decide) (by decide) (by change 385 ≤ n; omega) (by change n ≤ 399; omega)
    priceMaple6b7n385k20 (by omega) (by decide) feeMaple6b7n385k20 (by decide) (by omega) (by omega) (by decide) (by omega)
end WorstPoint
end
end Conjectures.Erdos272
