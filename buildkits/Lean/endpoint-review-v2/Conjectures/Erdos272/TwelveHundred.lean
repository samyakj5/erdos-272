module

public import Conjectures.Erdos272.ThirteenTwenty
public import Conjectures.Erdos272.SlopeApply
public import Conjectures.Erdos272.SlopeFees0
public import Conjectures.Erdos272.SlopeFees1
public import Conjectures.Erdos272.SlopeFees2
public import Conjectures.Erdos272.SlopeTableBoth1200k2
public import Conjectures.Erdos272.SlopeTableBoth1200k12
public import Conjectures.Erdos272.SlopeTableBoth1200k28
public import Conjectures.Erdos272.SlopeTableBoth1200k31
public import Conjectures.Erdos272.SlopeTableBoth1200k16
public import Conjectures.Erdos272.SlopeTableBoth1200k18
public import Conjectures.Erdos272.SlopeTableBoth1200k19
public import Conjectures.Erdos272.SlopeTableBoth1200k20
public import Conjectures.Erdos272.SlopeTableBoth1280k20
public import Conjectures.Erdos272.SlopeTableBoth1200k21
public import Conjectures.Erdos272.SlopeTableBoth1250k21
public import Conjectures.Erdos272.SlopeTableBoth1200k22
public import Conjectures.Erdos272.SlopeTableBoth1230k22
public import Conjectures.Erdos272.SlopeTableBoth1291k22
public import Conjectures.Erdos272.SlopeTableBoth1200k23
public import Conjectures.Erdos272.SlopeTableBoth1230k23
public import Conjectures.Erdos272.SlopeTableBoth1280k23
public import Conjectures.Erdos272.SlopeTableBoth1200k24
public import Conjectures.Erdos272.SlopeTableBoth1250k24
public import Conjectures.Erdos272.SlopeTableBoth1200k25
public import Conjectures.Erdos272.SlopeTableBoth1280k25
public import Conjectures.Erdos272.SlopeTableBoth1200k26
public import Conjectures.Erdos272.SlopeTableBoth1280k26
public import Conjectures.Erdos272.SlopeTableSolo1200k2
public import Conjectures.Erdos272.SlopeTableSolo1287k2

/-! The exact maximum starting at twelve hundred points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Slope

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem bound_1200 (hn : 1200 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 1320 ≤ n
  · exact bound_1320 hM hf hb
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
    by_cases hn1286 : n ≤ 1286
    · exact r.slope_lone h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ tableSolo1200k2
        (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1286; omega)
        (slope1200Fee1286.trans (by decide : 17373600 ≤ 14478*1200)) (by decide) (by decide)
    exact r.slope_lone h hn₀ hu (by change Y.card*7 < B.card*5; omega) hs₀ tableSolo1287k2
      (by decide) (by decide) (by change 1287 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 13583*1287)) (by decide) (by decide)
  by_cases hy2 : Y.card ≤ 11
  · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k2 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 14567*1200)) hs₀ (by decide)
      (.inl (by decide))
  by_cases hy12 : Y.card ≤ 15
  · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k12 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 14567*1200)) hs₀ (by decide)
      (.inr ⟨28867,12,by decide,by omega,gainBoth1200k12,by decide,by decide⟩)
  by_cases hy16 : Y.card ≤ 17
  · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k16 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 14567*1200)) hs₀ (by decide)
      (.inr ⟨39569,16,by decide,by omega,gainBoth1200k16,by decide,by decide⟩)
  by_cases hy18 : Y.card ≤ 18
  · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k18 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 14567*1200)) hs₀ (by decide)
      (.inr ⟨44507,18,by decide,by omega,gainBoth1200k18,by decide,by decide⟩)
  by_cases hy19 : Y.card ≤ 19
  · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k19 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 14567*1200)) hs₀ (by decide)
      (.inr ⟨46865,19,by decide,by omega,gainBoth1200k19,by decide,by decide⟩)
  by_cases hy20 : Y.card ≤ 20
  · by_cases hn1279 : n ≤ 1279
    · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k20 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1279; omega)
        (slope1200Fee1279.trans (by decide : 17355300 ≤ 14463*1200)) hs₀ (by decide)
        (.inr ⟨49151,20,by decide,by omega,gainBoth1200k20,by decide,by decide⟩)
    exact r.slope_tight h hn₀ hu hk hl (tableBoth1280k20 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1280 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 13657*1280)) hs₀ (by decide)
      (.inr ⟨50711,20,by decide,by omega,gainBoth1280k20,by decide,by decide⟩)
  by_cases hy21 : Y.card ≤ 21
  · by_cases hn1249 : n ≤ 1249
    · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k21 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1249; omega)
        (slope1200Fee1249.trans (by decide : 17254800 ≤ 14379*1200)) hs₀ (by decide)
        (.inr ⟨51360,21,by decide,by omega,gainBoth1200k21,by decide,by decide⟩)
    exact r.slope_tight h hn₀ hu hk hl (tableBoth1250k21 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1250 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 13985*1250)) hs₀ (by decide)
      (.inr ⟨52092,21,by decide,by omega,gainBoth1250k21,by decide,by decide⟩)
  by_cases hy22 : Y.card ≤ 22
  · by_cases hn1229 : n ≤ 1229
    · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1229; omega)
        (slope1200Fee1229.trans (by decide : 17181600 ≤ 14318*1200)) hs₀ (by decide)
        (.inr ⟨53488,22,by decide,by omega,gainBoth1200k22,by decide,by decide⟩)
    by_cases hn1290 : n ≤ 1290
    · exact r.slope_tight h hn₀ hu hk hl (tableBoth1230k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1230 ≤ n; omega) (by change n ≤ 1290; omega)
        (slope1200Fee1290.trans (by decide : 17386050 ≤ 14135*1230)) hs₀ (by decide)
        (.inr ⟨54262,22,by decide,by omega,gainBoth1230k22,by decide,by decide⟩)
    exact r.slope_tight h hn₀ hu hk hl (tableBoth1291k22 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1291 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 13541*1291)) hs₀ (by decide)
      (.inr ⟨55154,22,by decide,by omega,gainBoth1291k22,by decide,by decide⟩)
  by_cases hy23 : Y.card ≤ 23
  · by_cases hn1229 : n ≤ 1229
    · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k23 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1229; omega)
        (slope1200Fee1229.trans (by decide : 17181600 ≤ 14318*1200)) hs₀ (by decide)
        (.inr ⟨55534,23,by decide,by omega,gainBoth1200k23,by decide,by decide⟩)
    by_cases hn1279 : n ≤ 1279
    · exact r.slope_tight h hn₀ hu hk hl (tableBoth1230k23 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1230 ≤ n; omega) (by change n ≤ 1279; omega)
        (slope1200Fee1279.trans (by decide : 17355300 ≤ 14110*1230)) hs₀ (by decide)
        (.inr ⟨56353,23,by decide,by omega,gainBoth1230k23,by decide,by decide⟩)
    exact r.slope_tight h hn₀ hu hk hl (tableBoth1280k23 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1280 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 13657*1280)) hs₀ (by decide)
      (.inr ⟨57261,23,by decide,by omega,gainBoth1280k23,by decide,by decide⟩)
  by_cases hy24 : Y.card ≤ 24
  · by_cases hn1249 : n ≤ 1249
    · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k24 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1249; omega)
        (slope1200Fee1249.trans (by decide : 17254800 ≤ 14379*1200)) hs₀ (by decide)
        (.inr ⟨57492,24,by decide,by omega,gainBoth1200k24,by decide,by decide⟩)
    exact r.slope_tight h hn₀ hu hk hl (tableBoth1250k24 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1250 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 13985*1250)) hs₀ (by decide)
      (.inr ⟨58361,24,by decide,by omega,gainBoth1250k24,by decide,by decide⟩)
  by_cases hy25 : Y.card ≤ 25
  · by_cases hn1279 : n ≤ 1279
    · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k25 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1279; omega)
        (slope1200Fee1279.trans (by decide : 17355300 ≤ 14463*1200)) hs₀ (by decide)
        (.inr ⟨59364,25,by decide,by omega,gainBoth1200k25,by decide,by decide⟩)
    exact r.slope_tight h hn₀ hu hk hl (tableBoth1280k25 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1280 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 13657*1280)) hs₀ (by decide)
      (.inr ⟨61240,25,by decide,by omega,gainBoth1280k25,by decide,by decide⟩)
  by_cases hy26 : Y.card ≤ 27
  · by_cases hn1279 : n ≤ 1279
    · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k26 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1279; omega)
        (slope1200Fee1279.trans (by decide : 17355300 ≤ 14463*1200)) hs₀ (by decide)
        (.inr ⟨61146,26,by decide,by omega,gainBoth1200k26,by decide,by decide⟩)
    exact r.slope_tight h hn₀ hu hk hl (tableBoth1280k26 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1280 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 13657*1280)) hs₀ (by decide)
      (.inr ⟨63106,26,by decide,by omega,gainBoth1280k26,by decide,by decide⟩)
  by_cases hy28 : Y.card ≤ 30
  · exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k28 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1319; omega)
      (slope1200Fee1319.trans (by decide : 17480400 ≤ 14567*1200)) hs₀ (by decide)
      (.inr ⟨64427,28,by decide,by omega,gainBoth1200k28,by decide,by decide⟩)
  exact r.slope_tight h hn₀ hu hk hl (tableBoth1200k31 Y.card (by omega) (by omega))
    (by decide) (by decide) (by change 1200 ≤ n; omega) (by change n ≤ 1319; omega)
    (slope1200Fee1319.trans (by decide : 17480400 ≤ 14567*1200)) hs₀ (by decide)
    (.inr ⟨68594,31,by decide,by omega,gainBoth1200k31,by decide,by decide⟩)

theorem exact_1200 (hn : 1200 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_1200 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_1200 (hn : 1200 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_1200 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_1200 :
    ∀ n : ℕ, 1200 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_1200 hn).1,?_⟩
  exact fun _ h => (exact_1200 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
