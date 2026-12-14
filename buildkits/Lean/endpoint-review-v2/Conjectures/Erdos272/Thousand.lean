module

public import Conjectures.Erdos272.ElevenHundred
public import Conjectures.Erdos272.HitSolo
public import Conjectures.Erdos272.HitFeeBoth1000k2
public import Conjectures.Erdos272.HitFeeBoth1000k11
public import Conjectures.Erdos272.HitFeeBoth1000k14
public import Conjectures.Erdos272.HitFeeBoth1000k16
public import Conjectures.Erdos272.HitFeeBoth1000k17
public import Conjectures.Erdos272.HitFeeBoth1000k18
public import Conjectures.Erdos272.HitFeeBoth1080k18
public import Conjectures.Erdos272.HitFeeBoth1000k19
public import Conjectures.Erdos272.HitFeeBoth1040k19
public import Conjectures.Erdos272.HitFeeBoth1000k20
public import Conjectures.Erdos272.HitFeeBoth1008k20
public import Conjectures.Erdos272.HitFeeBoth1020k20
public import Conjectures.Erdos272.HitFeeBoth1040k20
public import Conjectures.Erdos272.HitFeeBoth1080k20
public import Conjectures.Erdos272.HitFeeBoth1000k21
public import Conjectures.Erdos272.HitFeeBoth1002k21
public import Conjectures.Erdos272.HitFeeBoth1006k21
public import Conjectures.Erdos272.HitFeeBoth1011k21
public import Conjectures.Erdos272.HitFeeBoth1020k21
public import Conjectures.Erdos272.HitFeeBoth1037k21
public import Conjectures.Erdos272.HitFeeBoth1056k21
public import Conjectures.Erdos272.HitFeeBoth1095k21
public import Conjectures.Erdos272.HitFeeBoth1000k22
public import Conjectures.Erdos272.HitFeeBoth1020k22
public import Conjectures.Erdos272.HitFeeBoth1056k22
public import Conjectures.Erdos272.HitFeeBoth1000k23
public import Conjectures.Erdos272.HitFeeBoth1040k23
public import Conjectures.Erdos272.HitFeeBoth1000k24
public import Conjectures.Erdos272.HitFeeBoth1056k24
public import Conjectures.Erdos272.HitFeeBoth1000k25
public import Conjectures.Erdos272.HitFeeBoth1040k25
public import Conjectures.Erdos272.HitFeeBoth1000k26
public import Conjectures.Erdos272.HitFeeBoth1080k26
public import Conjectures.Erdos272.HitFeeBoth1000k28
public import Conjectures.Erdos272.HitFeeBoth1000k31
public import Conjectures.Erdos272.HitFeeSolo1000k2
public import Conjectures.Erdos272.HitFeeSolo1000k19
public import Conjectures.Erdos272.HitFeeSolo1000k22
public import Conjectures.Erdos272.HitFeeSolo1000k24
public import Conjectures.Erdos272.HitFeeSolo1000k26
public import Conjectures.Erdos272.HitFeeSolo1000k29
public import Conjectures.Erdos272.HitFeeSolo1080k29
public import Conjectures.Erdos272.HitFeeSolo1000k34
public import Conjectures.Erdos272.HitFeeSolo1000k40

/-! The exact maximum starting at one thousand points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.HitCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem bound_1000 (hn : 1000 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 1100 ≤ n
  · exact bound_1100 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  have hn' : 1000 ≤ n := by omega
  have hu1 : n ≤ 1499 := by omega
  have hr := h.regular1000 hn' hu1
  by_cases hh : 25*B.card ≤ 2*n
  case neg => exact h.dominant1000 hn' hu1 hr (by omega)
  by_cases hs' : 1000*B.card ≤ 49*n
  case neg => exact h.middle1000 hn' hr (by omega) hh
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  have hn₀ : 740 ≤ n := by omega
  have hu : n ≤ 1319 := by omega
  have hs₀ : 50*B.card ≤ 3*n := by omega
  by_cases hl : B.card*5 ≤ Y.card*8
  case neg =>
    by_cases hy2 : B.card ≤ 18
    · exact r.hit_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo1000k2 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
        priceSolo1000k2 (by omega) (by decide) (by decide)
    by_cases hy19 : B.card ≤ 21
    · exact r.hit_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo1000k19 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
        priceSolo1000k19 (by omega) (by decide) (by decide)
    by_cases hy22 : B.card ≤ 23
    · exact r.hit_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo1000k22 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
        priceSolo1000k22 (by omega) (by decide) (by decide)
    by_cases hy24 : B.card ≤ 25
    · exact r.hit_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo1000k24 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
        priceSolo1000k24 (by omega) (by decide) (by decide)
    by_cases hy26 : B.card ≤ 28
    · exact r.hit_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo1000k26 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
        priceSolo1000k26 (by omega) (by decide) (by decide)
    by_cases hy29 : B.card ≤ 33
    · by_cases hn1079 : n ≤ 1079
      · exact r.hit_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo1000k29 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1079; omega)
          priceSolo1000k29 (by omega) (by decide) (by decide)
      exact r.hit_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo1080k29 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1080 ≤ n; omega) (by change n ≤ 1099; omega)
        priceSolo1080k29 (by omega) (by decide) (by decide)
    by_cases hy34 : B.card ≤ 39
    · exact r.hit_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo1000k34 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
        priceSolo1000k34 (by omega) (by decide) (by decide)
    exact r.hit_cell h hn₀ hu (by change Y.card*8 < B.card*5; omega) hs₀ (tableSolo1000k40 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
      priceSolo1000k40 (by omega) (by decide) (by decide)
  by_cases hy2 : Y.card ≤ 10
  · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k2 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1000k2 (by omega) hs₀ (by decide)
      (.inl (by decide))
  by_cases hy11 : Y.card ≤ 13
  · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k11 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1000k11 (by omega) hs₀ (by decide)
      (.inr ⟨24649,11,by decide,by omega,gainBoth1000k11,by decide,by decide⟩)
  by_cases hy14 : Y.card ≤ 15
  · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k14 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1000k14 (by omega) hs₀ (by decide)
      (.inr ⟨32826,14,by decide,by omega,gainBoth1000k14,by decide,by decide⟩)
  by_cases hy16 : Y.card ≤ 16
  · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k16 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1000k16 (by omega) hs₀ (by decide)
      (.inr ⟨37892,16,by decide,by omega,gainBoth1000k16,by decide,by decide⟩)
  by_cases hy17 : Y.card ≤ 17
  · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k17 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1000k17 (by omega) hs₀ (by decide)
      (.inr ⟨40303,17,by decide,by omega,gainBoth1000k17,by decide,by decide⟩)
  by_cases hy18 : Y.card ≤ 18
  · by_cases hn1079 : n ≤ 1079
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k18 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1079; omega)
        priceBoth1000k18 (by omega) hs₀ (by decide)
        (.inr ⟨42631,18,by decide,by omega,gainBoth1000k18,by decide,by decide⟩)
    exact r.hit_tight h hn₀ hu hk hl (tableBoth1080k18 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1080 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1080k18 (by omega) hs₀ (by decide)
      (.inr ⟨43072,18,by decide,by omega,gainBoth1080k18,by decide,by decide⟩)
  by_cases hy19 : Y.card ≤ 19
  · by_cases hn1039 : n ≤ 1039
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k19 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1039; omega)
        priceBoth1000k19 (by omega) hs₀ (by decide)
        (.inr ⟨44872,19,by decide,by omega,gainBoth1000k19,by decide,by decide⟩)
    exact r.hit_tight h hn₀ hu hk hl (tableBoth1040k19 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1040 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1040k19 (by omega) hs₀ (by decide)
      (.inr ⟨45359,19,by decide,by omega,gainBoth1040k19,by decide,by decide⟩)
  by_cases hy20 : Y.card ≤ 20
  · by_cases hn1007 : n ≤ 1007
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k20 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1007; omega)
        priceBoth1000k20 (by omega) hs₀ (by decide)
        (.inr ⟨47569,20,by decide,by omega,gainBoth1000k20,by decide,by decide⟩)
    by_cases hn1019 : n ≤ 1019
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1008k20 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1008 ≤ n; omega) (by change n ≤ 1019; omega)
        priceBoth1008k20 (by omega) hs₀ (by decide)
        (.inr ⟨47024,20,by decide,by omega,gainBoth1008k20,by decide,by decide⟩)
    by_cases hn1039 : n ≤ 1039
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1020k20 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1020 ≤ n; omega) (by change n ≤ 1039; omega)
        priceBoth1020k20 (by omega) hs₀ (by decide)
        (.inr ⟨47490,20,by decide,by omega,gainBoth1020k20,by decide,by decide⟩)
    by_cases hn1079 : n ≤ 1079
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1040k20 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1040 ≤ n; omega) (by change n ≤ 1079; omega)
        priceBoth1040k20 (by omega) hs₀ (by decide)
        (.inr ⟨47666,20,by decide,by omega,gainBoth1040k20,by decide,by decide⟩)
    exact r.hit_tight h hn₀ hu hk hl (tableBoth1080k20 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1080 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1080k20 (by omega) hs₀ (by decide)
      (.inr ⟨47565,20,by decide,by omega,gainBoth1080k20,by decide,by decide⟩)
  by_cases hy21 : Y.card ≤ 21
  · by_cases hn1001 : n ≤ 1001
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1001; omega)
        priceBoth1000k21 (by omega) hs₀ (by decide)
        (.inr ⟨49741,21,by decide,by omega,gainBoth1000k21,by decide,by decide⟩)
    by_cases hn1005 : n ≤ 1005
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1002k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1002 ≤ n; omega) (by change n ≤ 1005; omega)
        priceBoth1002k21 (by omega) hs₀ (by decide)
        (.inr ⟨49624,21,by decide,by omega,gainBoth1002k21,by decide,by decide⟩)
    by_cases hn1010 : n ≤ 1010
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1006k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1006 ≤ n; omega) (by change n ≤ 1010; omega)
        priceBoth1006k21 (by omega) hs₀ (by decide)
        (.inr ⟨49087,21,by decide,by omega,gainBoth1006k21,by decide,by decide⟩)
    by_cases hn1019 : n ≤ 1019
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1011k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1011 ≤ n; omega) (by change n ≤ 1019; omega)
        priceBoth1011k21 (by omega) hs₀ (by decide)
        (.inr ⟨49950,21,by decide,by omega,gainBoth1011k21,by decide,by decide⟩)
    by_cases hn1036 : n ≤ 1036
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1020k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1020 ≤ n; omega) (by change n ≤ 1036; omega)
        priceBoth1020k21 (by omega) hs₀ (by decide)
        (.inr ⟨49560,21,by decide,by omega,gainBoth1020k21,by decide,by decide⟩)
    by_cases hn1055 : n ≤ 1055
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1037k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1037 ≤ n; omega) (by change n ≤ 1055; omega)
        priceBoth1037k21 (by omega) hs₀ (by decide)
        (.inr ⟨50053,21,by decide,by omega,gainBoth1037k21,by decide,by decide⟩)
    by_cases hn1094 : n ≤ 1094
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1056k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1056 ≤ n; omega) (by change n ≤ 1094; omega)
        priceBoth1056k21 (by omega) hs₀ (by decide)
        (.inr ⟨49686,21,by decide,by omega,gainBoth1056k21,by decide,by decide⟩)
    exact r.hit_tight h hn₀ hu hk hl (tableBoth1095k21 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1095 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1095k21 (by omega) hs₀ (by decide)
      (.inr ⟨51302,21,by decide,by omega,gainBoth1095k21,by decide,by decide⟩)
  by_cases hy22 : Y.card ≤ 22
  · by_cases hn1019 : n ≤ 1019
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1019; omega)
        priceBoth1000k22 (by omega) hs₀ (by decide)
        (.inr ⟨51053,22,by decide,by omega,gainBoth1000k22,by decide,by decide⟩)
    by_cases hn1055 : n ≤ 1055
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1020k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1020 ≤ n; omega) (by change n ≤ 1055; omega)
        priceBoth1020k22 (by omega) hs₀ (by decide)
        (.inr ⟨51539,22,by decide,by omega,gainBoth1020k22,by decide,by decide⟩)
    exact r.hit_tight h hn₀ hu hk hl (tableBoth1056k22 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1056 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1056k22 (by omega) hs₀ (by decide)
      (.inr ⟨51721,22,by decide,by omega,gainBoth1056k22,by decide,by decide⟩)
  by_cases hy23 : Y.card ≤ 23
  · by_cases hn1039 : n ≤ 1039
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k23 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1039; omega)
        priceBoth1000k23 (by omega) hs₀ (by decide)
        (.inr ⟨52924,23,by decide,by omega,gainBoth1000k23,by decide,by decide⟩)
    exact r.hit_tight h hn₀ hu hk hl (tableBoth1040k23 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1040 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1040k23 (by omega) hs₀ (by decide)
      (.inr ⟨53665,23,by decide,by omega,gainBoth1040k23,by decide,by decide⟩)
  by_cases hy24 : Y.card ≤ 24
  · by_cases hn1055 : n ≤ 1055
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k24 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1055; omega)
        priceBoth1000k24 (by omega) hs₀ (by decide)
        (.inr ⟨54693,24,by decide,by omega,gainBoth1000k24,by decide,by decide⟩)
    exact r.hit_tight h hn₀ hu hk hl (tableBoth1056k24 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1056 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1056k24 (by omega) hs₀ (by decide)
      (.inr ⟨55516,24,by decide,by omega,gainBoth1056k24,by decide,by decide⟩)
  by_cases hy25 : Y.card ≤ 25
  · by_cases hn1039 : n ≤ 1039
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k25 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1039; omega)
        priceBoth1000k25 (by omega) hs₀ (by decide)
        (.inr ⟨56359,25,by decide,by omega,gainBoth1000k25,by decide,by decide⟩)
    exact r.hit_tight h hn₀ hu hk hl (tableBoth1040k25 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1040 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1040k25 (by omega) hs₀ (by decide)
      (.inr ⟨57271,25,by decide,by omega,gainBoth1040k25,by decide,by decide⟩)
  by_cases hy26 : Y.card ≤ 27
  · by_cases hn1079 : n ≤ 1079
    · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k26 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1079; omega)
        priceBoth1000k26 (by omega) hs₀ (by decide)
        (.inr ⟨57921,26,by decide,by omega,gainBoth1000k26,by decide,by decide⟩)
    exact r.hit_tight h hn₀ hu hk hl (tableBoth1080k26 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1080 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1080k26 (by omega) hs₀ (by decide)
      (.inr ⟨58925,26,by decide,by omega,gainBoth1080k26,by decide,by decide⟩)
  by_cases hy28 : Y.card ≤ 30
  · exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k28 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
      priceBoth1000k28 (by omega) hs₀ (by decide)
      (.inr ⟨60708,28,by decide,by omega,gainBoth1000k28,by decide,by decide⟩)
  exact r.hit_tight h hn₀ hu hk hl (tableBoth1000k31 Y.card (by omega) (by omega))
    (by decide) (by decide) (by change 1000 ≤ n; omega) (by change n ≤ 1099; omega)
    priceBoth1000k31 (by omega) hs₀ (by decide)
    (.inr ⟨64008,31,by decide,by omega,gainBoth1000k31,by decide,by decide⟩)

theorem exact_1000 (hn : 1000 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_1000 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_1000 (hn : 1000 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_1000 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_1000 :
    ∀ n : ℕ, 1000 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_1000 hn).1,?_⟩
  exact fun _ h => (exact_1000 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
