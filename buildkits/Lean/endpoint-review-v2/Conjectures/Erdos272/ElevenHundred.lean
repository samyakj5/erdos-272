module

public import Conjectures.Erdos272.TwelveHundred
public import Conjectures.Erdos272.AscentSolo
public import Conjectures.Erdos272.AscentFeeBoth1100k2
public import Conjectures.Erdos272.AscentFeeBoth1100k12
public import Conjectures.Erdos272.AscentFeeBoth1100k16
public import Conjectures.Erdos272.AscentFeeBoth1100k17
public import Conjectures.Erdos272.AscentFeeBoth1190k17
public import Conjectures.Erdos272.AscentFeeBoth1100k18
public import Conjectures.Erdos272.AscentFeeBoth1150k18
public import Conjectures.Erdos272.AscentFeeBoth1100k19
public import Conjectures.Erdos272.AscentFeeBoth1116k19
public import Conjectures.Erdos272.AscentFeeBoth1142k19
public import Conjectures.Erdos272.AscentFeeBoth1100k20
public import Conjectures.Erdos272.AscentFeeBoth1103k20
public import Conjectures.Erdos272.AscentFeeBoth1109k20
public import Conjectures.Erdos272.AscentFeeBoth1119k20
public import Conjectures.Erdos272.AscentFeeBoth1135k20
public import Conjectures.Erdos272.AscentFeeBoth1161k20
public import Conjectures.Erdos272.AscentFeeBoth1100k21
public import Conjectures.Erdos272.AscentFeeBoth1101k21
public import Conjectures.Erdos272.AscentFeeBoth1104k21
public import Conjectures.Erdos272.AscentFeeBoth1107k21
public import Conjectures.Erdos272.AscentFeeBoth1115k21
public import Conjectures.Erdos272.AscentFeeBoth1125k21
public import Conjectures.Erdos272.AscentFeeBoth1141k21
public import Conjectures.Erdos272.AscentFeeBoth1167k21
public import Conjectures.Erdos272.AscentFeeBoth1100k22
public import Conjectures.Erdos272.AscentFeeBoth1110k22
public import Conjectures.Erdos272.AscentFeeBoth1130k22
public import Conjectures.Erdos272.AscentFeeBoth1156k22
public import Conjectures.Erdos272.AscentFeeBoth1100k23
public import Conjectures.Erdos272.AscentFeeBoth1130k23
public import Conjectures.Erdos272.AscentFeeBoth1170k23
public import Conjectures.Erdos272.AscentFeeBoth1100k24
public import Conjectures.Erdos272.AscentFeeBoth1161k24
public import Conjectures.Erdos272.AscentFeeBoth1100k25
public import Conjectures.Erdos272.AscentFeeBoth1190k25
public import Conjectures.Erdos272.AscentFeeBoth1100k26
public import Conjectures.Erdos272.AscentFeeBoth1100k28
public import Conjectures.Erdos272.AscentFeeBoth1100k31
public import Conjectures.Erdos272.AscentFeeSoloCell1100k2
public import Conjectures.Erdos272.AscentFeeSoloCell1100k21
public import Conjectures.Erdos272.AscentFeeSoloCell1151k21
public import Conjectures.Erdos272.AscentFeeSoloCell1100k25
public import Conjectures.Erdos272.AscentFeeSoloCell1139k25
public import Conjectures.Erdos272.AscentFeeSoloCell1100k27
public import Conjectures.Erdos272.AscentFeeSoloCell1117k27
public import Conjectures.Erdos272.AscentFeeSoloCell1151k27
public import Conjectures.Erdos272.AscentFeeSoloCell1100k28
public import Conjectures.Erdos272.AscentFeeSoloCell1151k28
public import Conjectures.Erdos272.AscentFeeSoloCell1100k29
public import Conjectures.Erdos272.AscentFeeSoloCell1151k29
public import Conjectures.Erdos272.AscentFeeSoloCell1100k31
public import Conjectures.Erdos272.AscentFeeSoloCell1100k34
public import Conjectures.Erdos272.AscentFeeSoloCell1100k40

/-! The exact maximum starting at eleven hundred points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Ascent

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem bound_1100 (hn : 1100 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 1200 ≤ n
  · exact bound_1200 hM hf hb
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
  by_cases hl : B.card*5 ≤ Y.card*7
  case neg =>
    by_cases hy2 : B.card ≤ 20
    · exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1100k2 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1199; omega)
        priceSoloCell1100k2 (by omega) (by decide) (by decide)
    by_cases hy21 : B.card ≤ 24
    · by_cases hn1150 : n ≤ 1150
      · exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1100k21 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1150; omega)
          priceSoloCell1100k21 (by omega) (by decide) (by decide)
      exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1151k21 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1151 ≤ n; omega) (by change n ≤ 1199; omega)
        priceSoloCell1151k21 (by omega) (by decide) (by decide)
    by_cases hy25 : B.card ≤ 26
    · by_cases hn1138 : n ≤ 1138
      · exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1100k25 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1138; omega)
          priceSoloCell1100k25 (by omega) (by decide) (by decide)
      exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1139k25 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1139 ≤ n; omega) (by change n ≤ 1199; omega)
        priceSoloCell1139k25 (by omega) (by decide) (by decide)
    by_cases hy27 : B.card ≤ 27
    · by_cases hn1116 : n ≤ 1116
      · exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1100k27 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1116; omega)
          priceSoloCell1100k27 (by omega) (by decide) (by decide)
      by_cases hn1150 : n ≤ 1150
      · exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1117k27 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 1117 ≤ n; omega) (by change n ≤ 1150; omega)
          priceSoloCell1117k27 (by omega) (by decide) (by decide)
      exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1151k27 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1151 ≤ n; omega) (by change n ≤ 1199; omega)
        priceSoloCell1151k27 (by omega) (by decide) (by decide)
    by_cases hy28 : B.card ≤ 28
    · by_cases hn1150 : n ≤ 1150
      · exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1100k28 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1150; omega)
          priceSoloCell1100k28 (by omega) (by decide) (by decide)
      exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1151k28 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1151 ≤ n; omega) (by change n ≤ 1199; omega)
        priceSoloCell1151k28 (by omega) (by decide) (by decide)
    by_cases hy29 : B.card ≤ 30
    · by_cases hn1150 : n ≤ 1150
      · exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1100k29 B.card (by omega) (by omega))
          (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1150; omega)
          priceSoloCell1100k29 (by omega) (by decide) (by decide)
      exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1151k29 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1151 ≤ n; omega) (by change n ≤ 1199; omega)
        priceSoloCell1151k29 (by omega) (by decide) (by decide)
    by_cases hy31 : B.card ≤ 33
    · exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1100k31 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1199; omega)
        priceSoloCell1100k31 (by omega) (by decide) (by decide)
    by_cases hy34 : B.card ≤ 39
    · exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1100k34 B.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1199; omega)
        priceSoloCell1100k34 (by omega) (by decide) (by decide)
    exact r.ascent_cell h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ (tableSoloCell1100k40 B.card (by omega) (by omega))
      (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1199; omega)
      priceSoloCell1100k40 (by omega) (by decide) (by decide)
  by_cases hy2 : Y.card ≤ 11
  · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k2 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1100k2 (by omega) hs₀ (by decide)
      (.inl (by decide))
  by_cases hy12 : Y.card ≤ 15
  · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k12 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1100k12 (by omega) hs₀ (by decide)
      (.inr ⟨28778,12,by decide,by omega,gainBoth1100k12,by decide,by decide⟩)
  by_cases hy16 : Y.card ≤ 16
  · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k16 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1100k16 (by omega) hs₀ (by decide)
      (.inr ⟨39373,16,by decide,by omega,gainBoth1100k16,by decide,by decide⟩)
  by_cases hy17 : Y.card ≤ 17
  · by_cases hn1189 : n ≤ 1189
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k17 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1189; omega)
        priceBoth1100k17 (by omega) hs₀ (by decide)
        (.inr ⟨41839,17,by decide,by omega,gainBoth1100k17,by decide,by decide⟩)
    exact r.ascent_tight h hn₀ hu hk hl (tableBoth1190k17 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1190 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1190k17 (by omega) hs₀ (by decide)
      (.inr ⟨42944,17,by decide,by omega,gainBoth1190k17,by decide,by decide⟩)
  by_cases hy18 : Y.card ≤ 18
  · by_cases hn1149 : n ≤ 1149
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k18 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1149; omega)
        priceBoth1100k18 (by omega) hs₀ (by decide)
        (.inr ⟨44233,18,by decide,by omega,gainBoth1100k18,by decide,by decide⟩)
    exact r.ascent_tight h hn₀ hu hk hl (tableBoth1150k18 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1150 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1150k18 (by omega) hs₀ (by decide)
      (.inr ⟨44491,18,by decide,by omega,gainBoth1150k18,by decide,by decide⟩)
  by_cases hy19 : Y.card ≤ 19
  · by_cases hn1115 : n ≤ 1115
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k19 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1115; omega)
        priceBoth1100k19 (by omega) hs₀ (by decide)
        (.inr ⟨46648,19,by decide,by omega,gainBoth1100k19,by decide,by decide⟩)
    by_cases hn1141 : n ≤ 1141
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1116k19 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1116 ≤ n; omega) (by change n ≤ 1141; omega)
        priceBoth1116k19 (by omega) hs₀ (by decide)
        (.inr ⟨46553,19,by decide,by omega,gainBoth1116k19,by decide,by decide⟩)
    exact r.ascent_tight h hn₀ hu hk hl (tableBoth1142k19 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1142 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1142k19 (by omega) hs₀ (by decide)
      (.inr ⟨46819,19,by decide,by omega,gainBoth1142k19,by decide,by decide⟩)
  by_cases hy20 : Y.card ≤ 20
  · by_cases hn1102 : n ≤ 1102
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k20 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1102; omega)
        priceBoth1100k20 (by omega) hs₀ (by decide)
        (.inr ⟨48980,20,by decide,by omega,gainBoth1100k20,by decide,by decide⟩)
    by_cases hn1108 : n ≤ 1108
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1103k20 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1103 ≤ n; omega) (by change n ≤ 1108; omega)
        priceBoth1103k20 (by omega) hs₀ (by decide)
        (.inr ⟨48871,20,by decide,by omega,gainBoth1103k20,by decide,by decide⟩)
    by_cases hn1118 : n ≤ 1118
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1109k20 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1109 ≤ n; omega) (by change n ≤ 1118; omega)
        priceBoth1109k20 (by omega) hs₀ (by decide)
        (.inr ⟨48980,20,by decide,by omega,gainBoth1109k20,by decide,by decide⟩)
    by_cases hn1134 : n ≤ 1134
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1119k20 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1119 ≤ n; omega) (by change n ≤ 1134; omega)
        priceBoth1119k20 (by omega) hs₀ (by decide)
        (.inr ⟨48794,20,by decide,by omega,gainBoth1119k20,by decide,by decide⟩)
    by_cases hn1160 : n ≤ 1160
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1135k20 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1135 ≤ n; omega) (by change n ≤ 1160; omega)
        priceBoth1135k20 (by omega) hs₀ (by decide)
        (.inr ⟨49044,20,by decide,by omega,gainBoth1135k20,by decide,by decide⟩)
    exact r.ascent_tight h hn₀ hu hk hl (tableBoth1161k20 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1161 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1161k20 (by omega) hs₀ (by decide)
      (.inr ⟨49328,20,by decide,by omega,gainBoth1161k20,by decide,by decide⟩)
  by_cases hy21 : Y.card ≤ 21
  · by_cases hn1100 : n ≤ 1100
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1100; omega)
        priceBoth1100k21 (by omega) hs₀ (by decide)
        (.inr ⟨52457,21,by decide,by omega,gainBoth1100k21,by decide,by decide⟩)
    by_cases hn1103 : n ≤ 1103
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1101k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1101 ≤ n; omega) (by change n ≤ 1103; omega)
        priceBoth1101k21 (by omega) hs₀ (by decide)
        (.inr ⟨51110,21,by decide,by omega,gainBoth1101k21,by decide,by decide⟩)
    by_cases hn1106 : n ≤ 1106
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1104k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1104 ≤ n; omega) (by change n ≤ 1106; omega)
        priceBoth1104k21 (by omega) hs₀ (by decide)
        (.inr ⟨51011,21,by decide,by omega,gainBoth1104k21,by decide,by decide⟩)
    by_cases hn1114 : n ≤ 1114
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1107k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1107 ≤ n; omega) (by change n ≤ 1114; omega)
        priceBoth1107k21 (by omega) hs₀ (by decide)
        (.inr ⟨51120,21,by decide,by omega,gainBoth1107k21,by decide,by decide⟩)
    by_cases hn1124 : n ≤ 1124
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1115k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1115 ≤ n; omega) (by change n ≤ 1124; omega)
        priceBoth1115k21 (by omega) hs₀ (by decide)
        (.inr ⟨50954,21,by decide,by omega,gainBoth1115k21,by decide,by decide⟩)
    by_cases hn1140 : n ≤ 1140
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1125k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1125 ≤ n; omega) (by change n ≤ 1140; omega)
        priceBoth1125k21 (by omega) hs₀ (by decide)
        (.inr ⟨51068,21,by decide,by omega,gainBoth1125k21,by decide,by decide⟩)
    by_cases hn1166 : n ≤ 1166
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1141k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1141 ≤ n; omega) (by change n ≤ 1166; omega)
        priceBoth1141k21 (by omega) hs₀ (by decide)
        (.inr ⟨51204,21,by decide,by omega,gainBoth1141k21,by decide,by decide⟩)
    exact r.ascent_tight h hn₀ hu hk hl (tableBoth1167k21 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1167 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1167k21 (by omega) hs₀ (by decide)
      (.inr ⟨51504,21,by decide,by omega,gainBoth1167k21,by decide,by decide⟩)
  by_cases hy22 : Y.card ≤ 22
  · by_cases hn1109 : n ≤ 1109
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1109; omega)
        priceBoth1100k22 (by omega) hs₀ (by decide)
        (.inr ⟨53064,22,by decide,by omega,gainBoth1100k22,by decide,by decide⟩)
    by_cases hn1129 : n ≤ 1129
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1110k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1110 ≤ n; omega) (by change n ≤ 1129; omega)
        priceBoth1110k22 (by omega) hs₀ (by decide)
        (.inr ⟨53027,22,by decide,by omega,gainBoth1110k22,by decide,by decide⟩)
    by_cases hn1155 : n ≤ 1155
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1130k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1130 ≤ n; omega) (by change n ≤ 1155; omega)
        priceBoth1130k22 (by omega) hs₀ (by decide)
        (.inr ⟨53280,22,by decide,by omega,gainBoth1130k22,by decide,by decide⟩)
    exact r.ascent_tight h hn₀ hu hk hl (tableBoth1156k22 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1156 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1156k22 (by omega) hs₀ (by decide)
      (.inr ⟨53602,22,by decide,by omega,gainBoth1156k22,by decide,by decide⟩)
  by_cases hy23 : Y.card ≤ 23
  · by_cases hn1129 : n ≤ 1129
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k23 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1129; omega)
        priceBoth1100k23 (by omega) hs₀ (by decide)
        (.inr ⟨55012,23,by decide,by omega,gainBoth1100k23,by decide,by decide⟩)
    by_cases hn1169 : n ≤ 1169
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1130k23 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1130 ≤ n; omega) (by change n ≤ 1169; omega)
        priceBoth1130k23 (by omega) hs₀ (by decide)
        (.inr ⟨55268,23,by decide,by omega,gainBoth1130k23,by decide,by decide⟩)
    exact r.ascent_tight h hn₀ hu hk hl (tableBoth1170k23 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1170 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1170k23 (by omega) hs₀ (by decide)
      (.inr ⟨55615,23,by decide,by omega,gainBoth1170k23,by decide,by decide⟩)
  by_cases hy24 : Y.card ≤ 24
  · by_cases hn1160 : n ≤ 1160
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k24 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1160; omega)
        priceBoth1100k24 (by omega) hs₀ (by decide)
        (.inr ⟨56898,24,by decide,by omega,gainBoth1100k24,by decide,by decide⟩)
    exact r.ascent_tight h hn₀ hu hk hl (tableBoth1161k24 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1161 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1161k24 (by omega) hs₀ (by decide)
      (.inr ⟨57543,24,by decide,by omega,gainBoth1161k24,by decide,by decide⟩)
  by_cases hy25 : Y.card ≤ 25
  · by_cases hn1189 : n ≤ 1189
    · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k25 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1189; omega)
        priceBoth1100k25 (by omega) hs₀ (by decide)
        (.inr ⟨58675,25,by decide,by omega,gainBoth1100k25,by decide,by decide⟩)
    exact r.ascent_tight h hn₀ hu hk hl (tableBoth1190k25 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1190 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1190k25 (by omega) hs₀ (by decide)
      (.inr ⟨60175,25,by decide,by omega,gainBoth1190k25,by decide,by decide⟩)
  by_cases hy26 : Y.card ≤ 27
  · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k26 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1100k26 (by omega) hs₀ (by decide)
      (.inr ⟨60355,26,by decide,by omega,gainBoth1100k26,by decide,by decide⟩)
  by_cases hy28 : Y.card ≤ 30
  · exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k28 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1199; omega)
      priceBoth1100k28 (by omega) hs₀ (by decide)
      (.inr ⟨63406,28,by decide,by omega,gainBoth1100k28,by decide,by decide⟩)
  exact r.ascent_tight h hn₀ hu hk hl (tableBoth1100k31 Y.card (by omega) (by omega))
    (by decide) (by decide) (by change 1100 ≤ n; omega) (by change n ≤ 1199; omega)
    priceBoth1100k31 (by omega) hs₀ (by decide)
    (.inr ⟨67172,31,by decide,by omega,gainBoth1100k31,by decide,by decide⟩)

theorem exact_1100 (hn : 1100 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_1100 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_1100 (hn : 1100 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_1100 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_1100 :
    ∀ n : ℕ, 1100 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_1100 hn).1,?_⟩
  exact fun _ h => (exact_1100 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
