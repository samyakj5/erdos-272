module

public import Conjectures.Erdos272.LindenPrice0
public import Conjectures.Erdos272.CoveTableLinden6b6n400k13
public import Conjectures.Erdos272.CoveTableLinden6b6n400k14
public import Conjectures.Erdos272.CoveTableLinden6b7n400k15
public import Conjectures.Erdos272.CoveTableLinden6b7n400k16
public import Conjectures.Erdos272.CoveTableLinden6b7n400k17
public import Conjectures.Erdos272.CoveTableLinden6b7n400k18
public import Conjectures.Erdos272.CoveTableLinden6b7n400k19
public import Conjectures.Erdos272.CoveTableLinden6b7n400k20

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
theorem Second.linden400 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 400 ≤ n) (hM : n ≤ 449) (hl : 2*Y.card < B.card)
    (hs : B.card ≤ 20) (hk : 6 ≤ Y.card) (ht : Y.card ≤ 7) : F.card ≤ szabo n := by
  by_cases h0 : B.card < 17
  · by_cases h1 : B.card < 15
    · by_cases h2 : B.card < 14
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*13 < B.card*7; omega)
          cLinden6b6n400k13_13 (by decide) (by decide) (by change 400 ≤ n; omega) (by change n ≤ 449; omega)
          priceLinden6b6n400k13 (by omega) (by decide) feeLinden6b6n400k13 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*14 < B.card*7; omega)
        cLinden6b6n400k14_14 (by decide) (by decide) (by change 400 ≤ n; omega) (by change n ≤ 449; omega)
        priceLinden6b6n400k14 (by omega) (by decide) feeLinden6b6n400k14 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h2 : B.card < 16
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*15 < B.card*8; omega)
        cLinden6b7n400k15_15 (by decide) (by decide) (by change 400 ≤ n; omega) (by change n ≤ 449; omega)
        priceLinden6b7n400k15 (by omega) (by decide) feeLinden6b7n400k15 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*16 < B.card*8; omega)
      cLinden6b7n400k16_16 (by decide) (by decide) (by change 400 ≤ n; omega) (by change n ≤ 449; omega)
      priceLinden6b7n400k16 (by omega) (by decide) feeLinden6b7n400k16 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h1 : B.card < 19
  · by_cases h2 : B.card < 18
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*17 < B.card*8; omega)
        cLinden6b7n400k17_17 (by decide) (by decide) (by change 400 ≤ n; omega) (by change n ≤ 449; omega)
        priceLinden6b7n400k17 (by omega) (by decide) feeLinden6b7n400k17 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*18 < B.card*8; omega)
      cLinden6b7n400k18_18 (by decide) (by decide) (by change 400 ≤ n; omega) (by change n ≤ 449; omega)
      priceLinden6b7n400k18 (by omega) (by decide) feeLinden6b7n400k18 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h2 : B.card < 20
  · exact r.mangrove h (by omega) (by omega) (by change Y.card*19 < B.card*8; omega)
      cLinden6b7n400k19_19 (by decide) (by decide) (by change 400 ≤ n; omega) (by change n ≤ 449; omega)
      priceLinden6b7n400k19 (by omega) (by decide) feeLinden6b7n400k19 (by decide) (by omega) (by omega) (by decide) (by omega)
  exact r.mangrove h (by omega) (by omega) (by change Y.card*20 < B.card*8; omega)
    cLinden6b7n400k20_20 (by decide) (by decide) (by change 400 ≤ n; omega) (by change n ≤ 449; omega)
    priceLinden6b7n400k20 (by omega) (by decide) feeLinden6b7n400k20 (by decide) (by omega) (by omega) (by decide) (by omega)
end WorstPoint
end
end Conjectures.Erdos272
