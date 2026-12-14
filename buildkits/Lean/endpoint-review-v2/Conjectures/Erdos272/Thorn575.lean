module

public import Conjectures.Erdos272.ThornPrice0
public import Conjectures.Erdos272.ThornPrice1
public import Conjectures.Erdos272.CoveTableThorn5b5n575k30
public import Conjectures.Erdos272.CoveTableThorn5b5n575k31
public import Conjectures.Erdos272.CoveTableThorn5b5n575k32
public import Conjectures.Erdos272.CoveTableThorn5b5n575k33
public import Conjectures.Erdos272.CoveTableThorn5b5n575k34
public import Conjectures.Erdos272.CoveTableThorn5b5n575k35
public import Conjectures.Erdos272.CoveTableThorn5b5n575k36
public import Conjectures.Erdos272.CoveTableThorn5b24n575k37
public import Conjectures.Erdos272.CoveTableThorn5b5n579k37
public import Conjectures.Erdos272.CoveTableThorn5b14n575k38
public import Conjectures.Erdos272.CoveTableThorn5b5n594k38
public import Conjectures.Erdos272.CoveTableThorn5b9n575k39
public import Conjectures.Erdos272.CoveTableThorn5b5n610k39
public import Conjectures.Erdos272.CoveTableThorn5b5n575k40
public import Conjectures.Erdos272.CoveTableThorn5b5n625k40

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
theorem Second.thorn575 {c u : ℤ} {Y : Block} (h : Witness F n c B) (r : Second F c u Y)
    (hn : 575 ≤ n) (hM : n ≤ 631)
    (hk : 5 ≤ Y.card) (hh : 30 ≤ B.card) (he : B.card ≤ 40)
    (hu : 10000*B.card ≤ 640*n → Y.card = 5)
    (h₁ : B.card = 37 → Y.card ≤ 24) (h₂ : B.card = 38 → Y.card ≤ 14)
    (h₃ : B.card = 39 → Y.card ≤ 9) (h₄ : B.card = 40 → Y.card ≤ 5) : F.card ≤ szabo n := by
  by_cases h0 : B.card < 36
  · by_cases h1 : B.card < 33
    · by_cases h2 : B.card < 32
      · by_cases h3 : B.card < 31
        · exact r.mangrove h (by omega) (by omega) (by change Y.card*30 < B.card*6; omega)
            cThorn5b5n575k30_30 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
            priceThorn5b5n575k30 (by omega) (by decide) feeThorn5b5n575k30 (by decide) (by omega) (by omega) (by decide) (by omega)
        exact r.mangrove h (by omega) (by omega) (by change Y.card*31 < B.card*6; omega)
          cThorn5b5n575k31_31 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceThorn5b5n575k31 (by omega) (by decide) feeThorn5b5n575k31 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*32 < B.card*6; omega)
        cThorn5b5n575k32_32 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
        priceThorn5b5n575k32 (by omega) (by decide) feeThorn5b5n575k32 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h2 : B.card < 35
    · by_cases h3 : B.card < 34
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*33 < B.card*6; omega)
          cThorn5b5n575k33_33 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceThorn5b5n575k33 (by omega) (by decide) feeThorn5b5n575k33 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*34 < B.card*6; omega)
        cThorn5b5n575k34_34 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
        priceThorn5b5n575k34 (by omega) (by decide) feeThorn5b5n575k34 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*35 < B.card*6; omega)
      cThorn5b5n575k35_35 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
      priceThorn5b5n575k35 (by omega) (by decide) feeThorn5b5n575k35 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h1 : B.card < 39
  · by_cases h2 : B.card < 38
    · by_cases h3 : B.card < 37
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*36 < B.card*6; omega)
          cThorn5b5n575k36_36 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 631; omega)
          priceThorn5b5n575k36 (by omega) (by decide) feeThorn5b5n575k36 (by decide) (by omega) (by omega) (by decide) (by omega)
      by_cases h4 : n < 579
      · exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*25; omega)
          cThorn5b24n575k37_37 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 578; omega)
          priceThorn5b24n575k37 (by omega) (by decide) feeThorn5b24n575k37 (by decide) (by omega) (by omega) (by decide) (by omega)
      exact r.mangrove h (by omega) (by omega) (by change Y.card*37 < B.card*6; omega)
        cThorn5b5n579k37_37 (by decide) (by decide) (by change 579 ≤ n; omega) (by change n ≤ 631; omega)
        priceThorn5b5n579k37 (by omega) (by decide) feeThorn5b5n579k37 (by decide) (by omega) (by omega) (by decide) (by omega)
    by_cases h3 : n < 594
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*15; omega)
        cThorn5b14n575k38_38 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 593; omega)
        priceThorn5b14n575k38 (by omega) (by decide) feeThorn5b14n575k38 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*38 < B.card*6; omega)
      cThorn5b5n594k38_38 (by decide) (by decide) (by change 594 ≤ n; omega) (by change n ≤ 631; omega)
      priceThorn5b5n594k38 (by omega) (by decide) feeThorn5b5n594k38 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h2 : B.card < 40
  · by_cases h3 : n < 610
    · exact r.mangrove h (by omega) (by omega) (by change Y.card*39 < B.card*10; omega)
        cThorn5b9n575k39_39 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 609; omega)
        priceThorn5b9n575k39 (by omega) (by decide) feeThorn5b9n575k39 (by decide) (by omega) (by omega) (by decide) (by omega)
    exact r.mangrove h (by omega) (by omega) (by change Y.card*39 < B.card*6; omega)
      cThorn5b5n610k39_39 (by decide) (by decide) (by change 610 ≤ n; omega) (by change n ≤ 631; omega)
      priceThorn5b5n610k39 (by omega) (by decide) feeThorn5b5n610k39 (by decide) (by omega) (by omega) (by decide) (by omega)
  by_cases h3 : n < 625
  · exact r.mangrove h (by omega) (by omega) (by change Y.card*40 < B.card*6; omega)
      cThorn5b5n575k40_40 (by decide) (by decide) (by change 575 ≤ n; omega) (by change n ≤ 624; omega)
      priceThorn5b5n575k40 (by omega) (by decide) feeThorn5b5n575k40 (by decide) (by omega) (by omega) (by decide) (by omega)
  exact r.mangrove h (by omega) (by omega) (by change Y.card*40 < B.card*6; omega)
    cThorn5b5n625k40_40 (by decide) (by decide) (by change 625 ≤ n; omega) (by change n ≤ 631; omega)
    priceThorn5b5n625k40 (by omega) (by decide) feeThorn5b5n625k40 (by decide) (by omega) (by omega) (by decide) (by omega)
end WorstPoint
end
end Conjectures.Erdos272
