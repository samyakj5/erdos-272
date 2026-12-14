module

public import Conjectures.Erdos272.FifteenHundred
public import Conjectures.Erdos272.ReachApply
public import Conjectures.Erdos272.DescentGiven
public import Conjectures.Erdos272.DescentMiddle
public import Conjectures.Erdos272.ReachFees0
public import Conjectures.Erdos272.ReachFees1
public import Conjectures.Erdos272.ReachFees2
public import Conjectures.Erdos272.ReachTableBoth1250k2
public import Conjectures.Erdos272.ReachTableBoth1250k12
public import Conjectures.Erdos272.ReachTableBoth1250k28
public import Conjectures.Erdos272.ReachTableBoth1320k16
public import Conjectures.Erdos272.ReachTableBoth1000k31
public import Conjectures.Erdos272.ReachTableSolo1250k2
public import Conjectures.Erdos272.ReachTableBoth1320k18
public import Conjectures.Erdos272.ReachTableBoth1320k19
public import Conjectures.Erdos272.ReachTableBoth1450k19
public import Conjectures.Erdos272.ReachTableBoth1320k20
public import Conjectures.Erdos272.ReachTableBoth1422k20
public import Conjectures.Erdos272.ReachTableBoth1320k21
public import Conjectures.Erdos272.ReachTableBoth1375k21
public import Conjectures.Erdos272.ReachTableBoth1320k22
public import Conjectures.Erdos272.ReachTableBoth1330k22
public import Conjectures.Erdos272.ReachTableBoth1350k22
public import Conjectures.Erdos272.ReachTableBoth1386k22
public import Conjectures.Erdos272.ReachTableBoth1459k22
public import Conjectures.Erdos272.ReachTableBoth1320k23
public import Conjectures.Erdos272.ReachTableBoth1336k23
public import Conjectures.Erdos272.ReachTableBoth1372k23
public import Conjectures.Erdos272.ReachTableBoth1423k23
public import Conjectures.Erdos272.ReachTableBoth1320k24
public import Conjectures.Erdos272.ReachTableBoth1356k24
public import Conjectures.Erdos272.ReachTableBoth1410k24
public import Conjectures.Erdos272.ReachTableBoth1320k25
public import Conjectures.Erdos272.ReachTableBoth1393k25
public import Conjectures.Erdos272.ReachTableBoth1320k26
public import Conjectures.Erdos272.ReachTableBoth1422k26
public import Conjectures.Erdos272.ReachTableBoth1320k27
public import Conjectures.Erdos272.ReachTableBoth1450k27

/-! The exact maximum from 1,320 points on. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Reach

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem bound_1320 (hn : 1320 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 1500 ≤ n
  · exact bound_1500 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  have hn' : 1000 ≤ n := by omega
  have hu : n ≤ 1499 := by omega
  have hr := h.regular1000 hn' hu
  by_cases hh : 25*B.card ≤ 2*n
  case neg => exact h.dominant1000 hn' hu hr (by omega)
  by_cases hs' : 1000*B.card ≤ 49*n
  case neg => exact h.middle1000 hn' hr (by omega) hh
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hl : B.card ≤ 2*Y.card
  case neg =>
    exact r.reach_lone h hn' hu (by omega) hs' tableSolo1250k2
      (by decide) (by decide) (by change 1250 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 14428*1250)) (by decide)
  by_cases hy2 : Y.card ≤ 11
  · exact r.reach_tight h hn' hu hk hl (tableBoth1250k2 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1250 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 14428*1250)) hs'
      (.inl (by decide))
  by_cases hy12 : Y.card ≤ 15
  · exact r.reach_tight h hn' hu hk hl (tableBoth1250k12 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1250 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 14428*1250)) hs'
      (.inr ⟨29392,12,by decide,by omega,gainBoth1250k12,by decide,by decide⟩)
  by_cases hy16 : Y.card ≤ 17
  · exact r.reach_tight h hn' hu hk hl (tableBoth1320k16 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1320 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 13662*1320)) hs'
      (.inr ⟨41208,16,by decide,by omega,gainBoth1320k16,by decide,by decide⟩)
  by_cases hy18 : Y.card ≤ 18
  · exact r.reach_tight h hn' hu hk hl (tableBoth1320k18 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1320 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 13662*1320)) hs'
      (.inr ⟨46223,18,by decide,by omega,gainBoth1320k18,by decide,by decide⟩)
  by_cases hy19 : Y.card ≤ 19
  · by_cases hn1449 : n ≤ 1449
    · exact r.reach_tight h hn' hu hk hl (tableBoth1320k19 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1320 ≤ n; omega) (by change n ≤ 1449; omega)
        (reach1320Fee1449.trans (by decide : 17887320 ≤ 13551*1320)) hs'
        (.inr ⟨48632,19,by decide,by omega,gainBoth1320k19,by decide,by decide⟩)
    exact r.reach_tight h hn' hu hk hl (tableBoth1450k19 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1450 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 12438*1450)) hs'
      (.inr ⟨50518,19,by decide,by omega,gainBoth1450k19,by decide,by decide⟩)
  by_cases hy20 : Y.card ≤ 20
  · by_cases hn1421 : n ≤ 1421
    · exact r.reach_tight h hn' hu hk hl (tableBoth1320k20 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1320 ≤ n; omega) (by change n ≤ 1421; omega)
        (reach1320Fee1421.trans (by decide : 17804160 ≤ 13488*1320)) hs'
        (.inr ⟨50971,20,by decide,by omega,gainBoth1320k20,by decide,by decide⟩)
    exact r.reach_tight h hn' hu hk hl (tableBoth1422k20 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1422 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 12682*1422)) hs'
      (.inr ⟨52397,20,by decide,by omega,gainBoth1422k20,by decide,by decide⟩)
  by_cases hy21 : Y.card ≤ 21
  · by_cases hn1374 : n ≤ 1374
    · exact r.reach_tight h hn' hu hk hl (tableBoth1320k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1320 ≤ n; omega) (by change n ≤ 1374; omega)
        (reach1320Fee1374.trans (by decide : 17657640 ≤ 13377*1320)) hs'
        (.inr ⟨53236,21,by decide,by omega,gainBoth1320k21,by decide,by decide⟩)
    exact r.reach_tight h hn' hu hk hl (tableBoth1375k21 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1375 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 13116*1375)) hs'
      (.inr ⟨53796,21,by decide,by omega,gainBoth1375k21,by decide,by decide⟩)
  by_cases hy22 : Y.card ≤ 22
  · by_cases hn1329 : n ≤ 1329
    · exact r.reach_tight h hn' hu hk hl (tableBoth1320k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1320 ≤ n; omega) (by change n ≤ 1329; omega)
        (reach1320Fee1329.trans (by decide : 17519040 ≤ 13272*1320)) hs'
        (.inr ⟨55429,22,by decide,by omega,gainBoth1320k22,by decide,by decide⟩)
    by_cases hn1349 : n ≤ 1349
    · exact r.reach_tight h hn' hu hk hl (tableBoth1330k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1330 ≤ n; omega) (by change n ≤ 1349; omega)
        (reach1320Fee1349.trans (by decide : 17581270 ≤ 13219*1330)) hs'
        (.inr ⟨55682,22,by decide,by omega,gainBoth1330k22,by decide,by decide⟩)
    by_cases hn1385 : n ≤ 1385
    · exact r.reach_tight h hn' hu hk hl (tableBoth1350k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1350 ≤ n; omega) (by change n ≤ 1385; omega)
        (reach1320Fee1385.trans (by decide : 17693100 ≤ 13106*1350)) hs'
        (.inr ⟨56027,22,by decide,by omega,gainBoth1350k22,by decide,by decide⟩)
    by_cases hn1458 : n ≤ 1458
    · exact r.reach_tight h hn' hu hk hl (tableBoth1386k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1386 ≤ n; omega) (by change n ≤ 1458; omega)
        (reach1320Fee1458.trans (by decide : 17914050 ≤ 12925*1386)) hs'
        (.inr ⟨56554,22,by decide,by omega,gainBoth1386k22,by decide,by decide⟩)
    exact r.reach_tight h hn' hu hk hl (tableBoth1459k22 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1459 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 12361*1459)) hs'
      (.inr ⟨57644,22,by decide,by omega,gainBoth1459k22,by decide,by decide⟩)
  by_cases hy23 : Y.card ≤ 23
  · by_cases hn1335 : n ≤ 1335
    · exact r.reach_tight h hn' hu hk hl (tableBoth1320k23 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1320 ≤ n; omega) (by change n ≤ 1335; omega)
        (reach1320Fee1335.trans (by decide : 17540160 ≤ 13288*1320)) hs'
        (.inr ⟨57546,23,by decide,by omega,gainBoth1320k23,by decide,by decide⟩)
    by_cases hn1371 : n ≤ 1371
    · exact r.reach_tight h hn' hu hk hl (tableBoth1336k23 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1336 ≤ n; omega) (by change n ≤ 1371; omega)
        (reach1320Fee1371.trans (by decide : 17652568 ≤ 13213*1336)) hs'
        (.inr ⟨57929,23,by decide,by omega,gainBoth1336k23,by decide,by decide⟩)
    by_cases hn1422 : n ≤ 1422
    · exact r.reach_tight h hn' hu hk hl (tableBoth1372k23 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1372 ≤ n; omega) (by change n ≤ 1422; omega)
        (reach1320Fee1422.trans (by decide : 17804444 ≤ 12977*1372)) hs'
        (.inr ⟨58183,23,by decide,by omega,gainBoth1372k23,by decide,by decide⟩)
    exact r.reach_tight h hn' hu hk hl (tableBoth1423k23 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1423 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 12674*1423)) hs'
      (.inr ⟨59166,23,by decide,by omega,gainBoth1423k23,by decide,by decide⟩)
  by_cases hy24 : Y.card ≤ 24
  · by_cases hn1355 : n ≤ 1355
    · exact r.reach_tight h hn' hu hk hl (tableBoth1320k24 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1320 ≤ n; omega) (by change n ≤ 1355; omega)
        (reach1320Fee1355.trans (by decide : 17598240 ≤ 13332*1320)) hs'
        (.inr ⟨59587,24,by decide,by omega,gainBoth1320k24,by decide,by decide⟩)
    by_cases hn1409 : n ≤ 1409
    · exact r.reach_tight h hn' hu hk hl (tableBoth1356k24 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1356 ≤ n; omega) (by change n ≤ 1409; omega)
        (reach1320Fee1409.trans (by decide : 17769024 ≤ 13104*1356)) hs'
        (.inr ⟨60266,24,by decide,by omega,gainBoth1356k24,by decide,by decide⟩)
    exact r.reach_tight h hn' hu hk hl (tableBoth1410k24 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1410 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 12790*1410)) hs'
      (.inr ⟨61083,24,by decide,by omega,gainBoth1410k24,by decide,by decide⟩)
  by_cases hy25 : Y.card ≤ 25
  · by_cases hn1392 : n ≤ 1392
    · exact r.reach_tight h hn' hu hk hl (tableBoth1320k25 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1320 ≤ n; omega) (by change n ≤ 1392; omega)
        (reach1320Fee1392.trans (by decide : 17711760 ≤ 13418*1320)) hs'
        (.inr ⟨61547,25,by decide,by omega,gainBoth1320k25,by decide,by decide⟩)
    exact r.reach_tight h hn' hu hk hl (tableBoth1393k25 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1393 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 12946*1393)) hs'
      (.inr ⟨63110,25,by decide,by omega,gainBoth1393k25,by decide,by decide⟩)
  by_cases hy26 : Y.card ≤ 26
  · by_cases hn1421 : n ≤ 1421
    · exact r.reach_tight h hn' hu hk hl (tableBoth1320k26 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1320 ≤ n; omega) (by change n ≤ 1421; omega)
        (reach1320Fee1421.trans (by decide : 17804160 ≤ 13488*1320)) hs'
        (.inr ⟨63425,26,by decide,by omega,gainBoth1320k26,by decide,by decide⟩)
    exact r.reach_tight h hn' hu hk hl (tableBoth1422k26 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1422 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 12682*1422)) hs'
      (.inr ⟨65293,26,by decide,by omega,gainBoth1422k26,by decide,by decide⟩)
  by_cases hy27 : Y.card ≤ 27
  · by_cases hn1449 : n ≤ 1449
    · exact r.reach_tight h hn' hu hk hl (tableBoth1320k27 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1320 ≤ n; omega) (by change n ≤ 1449; omega)
        (reach1320Fee1449.trans (by decide : 17887320 ≤ 13551*1320)) hs'
        (.inr ⟨65214,27,by decide,by omega,gainBoth1320k27,by decide,by decide⟩)
    exact r.reach_tight h hn' hu hk hl (tableBoth1450k27 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1450 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 12438*1450)) hs'
      (.inr ⟨67735,27,by decide,by omega,gainBoth1450k27,by decide,by decide⟩)
  by_cases hy28 : Y.card ≤ 30
  · exact r.reach_tight h hn' hu hk hl (tableBoth1250k28 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1250 ≤ n; omega) (by change n ≤ 1499; omega)
      (reach1320Fee1499.trans (by decide : 18033778 ≤ 14428*1250)) hs'
      (.inr ⟨65537,28,by decide,by omega,gainBoth1250k28,by decide,by decide⟩)
  exact r.reach_tight h hn' hu hk hl (tableBoth1000k31 Y.card (by omega) (by omega))
    (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1499; omega)
    (reach1320Fee1499.trans (by decide : 18033778 ≤ 18034*1000)) hs'
    (.inr ⟨64008,31,by decide,by omega,gainBoth1000k31,by decide,by decide⟩)

theorem exact_1320 (hn : 1320 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_1320 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_1320 (hn : 1320 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_1320 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_1320 :
    ∀ n : ℕ, 1320 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_1320 hn).1,?_⟩
  exact fun _ h => (exact_1320 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
