module

public import Conjectures.Erdos272.SeventeenSixty
public import Conjectures.Erdos272.ProbeApply
public import Conjectures.Erdos272.FiniteTen
public import Conjectures.Erdos272.ProbeTable1500k16
public import Conjectures.Erdos272.ProbeTable1500k19
public import Conjectures.Erdos272.ProbeTable1500k2
public import Conjectures.Erdos272.ProbeTable1500k22
public import Conjectures.Erdos272.ProbeTable1500k24
public import Conjectures.Erdos272.ProbeTable1500k26
public import Conjectures.Erdos272.ProbeTable1500k28
public import Conjectures.Erdos272.ProbeTable1500k30
public import Conjectures.Erdos272.ProbeTable1500k35
public import Conjectures.Erdos272.ProbeTable1550k22
public import Conjectures.Erdos272.ProbeTable1550k24
public import Conjectures.Erdos272.ProbeTable1550k26
public import Conjectures.Erdos272.ProbeTable1550k28
public import Conjectures.Erdos272.ProbeTable1630k22
public import Conjectures.Erdos272.ProbeTable1630k24
public import Conjectures.Erdos272.ProbeTable1630k26
public import Conjectures.Erdos272.ProbeTable1630k28

/-! The unrestricted maximum through ten points and on all boards with at least 1,500 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Probe

set_option maxRecDepth 36000
set_option maxHeartbeats 8000000

theorem ray1500 : toll policy1500k22 := by unfold toll; decide +kernel
theorem ray1550 : toll policy1550k22 := by unfold toll; decide +kernel
theorem ray1630 : toll policy1630k22 := by unfold toll; decide +kernel

theorem bound_1500 (hn : 1500 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 1760 ≤ n
  · exact bound_1760 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  by_cases hh : 25*B.card ≤ 2*n
  case neg => exact h.dominant_given (by omega) (by omega) (h.regular1500 hn (by omega)) (by omega)
  by_cases hs' : 25*B.card ≤ n
  case neg => exact h.middle_given (by omega) (h.regular1500 hn (by omega)) (by omega) hh
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hl : B.card ≤ 2*Y.card
  case neg => exact r.probe_separate h hn (by omega) hs' (by omega)
  by_cases hy2 : Y.card ≤ 15
  · exact r.probe_tight h hn (by omega) hk hl (table1500k2 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1500 ≤ n; omega) (by change n ≤ 1759; omega)
      solo_toll hs'
      (.inl (by decide))
  by_cases hy16 : Y.card ≤ 18
  · exact r.probe_tight h hn (by omega) hk hl (table1500k16 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1500 ≤ n; omega) (by change n ≤ 1759; omega)
      solo_toll hs'
      (.inr ⟨43137,16,by decide,by omega,gain1500k16,by decide,by decide⟩)
  by_cases hy19 : Y.card ≤ 21
  · exact r.probe_tight h hn (by omega) hk hl (table1500k19 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1500 ≤ n; omega) (by change n ≤ 1759; omega)
      solo_toll hs'
      (.inr ⟨50751,19,by decide,by omega,gain1500k19,by decide,by decide⟩)
  by_cases hy35 : 35 ≤ Y.card
  · exact r.probe_tight h hn (by omega) hk hl (table1500k35 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1500 ≤ n; omega) (by change n ≤ 1759; omega)
      solo_toll hs'
      (.inr ⟨80522,35,by decide,by omega,gain1500k35,by decide,by decide⟩)
  by_cases hy30 : 30 ≤ Y.card
  · exact r.probe_tight h hn (by omega) hk hl (table1500k30 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1500 ≤ n; omega) (by change n ≤ 1759; omega)
      solo_toll hs'
      (.inr ⟨73446,30,by decide,by omega,gain1500k30,by decide,by decide⟩)
  by_cases hy22 : Y.card ≤ 23
  · by_cases hn1500 : n ≤ 1549
    · exact r.probe_tight h hn (by omega) hk hl (table1500k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1500 ≤ n; omega) (by change n ≤ 1549; omega)
        ray1500 hs'
        (.inr ⟨57812,22,by decide,by omega,gain1500k22,by decide,by decide⟩)
    by_cases hn1550 : n ≤ 1629
    · exact r.probe_tight h hn (by omega) hk hl (table1550k22 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1550 ≤ n; omega) (by change n ≤ 1629; omega)
        ray1550 hs'
        (.inr ⟨58490,22,by decide,by omega,gain1550k22,by decide,by decide⟩)
    exact r.probe_tight h hn (by omega) hk hl (table1630k22 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1630 ≤ n; omega) (by change n ≤ 1759; omega)
      ray1630 hs'
      (.inr ⟨59428,22,by decide,by omega,gain1630k22,by decide,by decide⟩)
  by_cases hy24 : Y.card ≤ 25
  · by_cases hn1500 : n ≤ 1549
    · exact r.probe_tight h hn (by omega) hk hl (table1500k24 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1500 ≤ n; omega) (by change n ≤ 1549; omega)
        ray1500 hs'
        (.inr ⟨62173,24,by decide,by omega,gain1500k24,by decide,by decide⟩)
    by_cases hn1550 : n ≤ 1629
    · exact r.probe_tight h hn (by omega) hk hl (table1550k24 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1550 ≤ n; omega) (by change n ≤ 1629; omega)
        ray1550 hs'
        (.inr ⟨62914,24,by decide,by omega,gain1550k24,by decide,by decide⟩)
    exact r.probe_tight h hn (by omega) hk hl (table1630k24 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1630 ≤ n; omega) (by change n ≤ 1759; omega)
      ray1630 hs'
      (.inr ⟨63959,24,by decide,by omega,gain1630k24,by decide,by decide⟩)
  by_cases hy26 : Y.card ≤ 27
  · by_cases hn1500 : n ≤ 1549
    · exact r.probe_tight h hn (by omega) hk hl (table1500k26 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1500 ≤ n; omega) (by change n ≤ 1549; omega)
        ray1500 hs'
        (.inr ⟨66240,26,by decide,by omega,gain1500k26,by decide,by decide⟩)
    by_cases hn1550 : n ≤ 1629
    · exact r.probe_tight h hn (by omega) hk hl (table1550k26 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1550 ≤ n; omega) (by change n ≤ 1629; omega)
        ray1550 hs'
        (.inr ⟨67064,26,by decide,by omega,gain1550k26,by decide,by decide⟩)
    exact r.probe_tight h hn (by omega) hk hl (table1630k26 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1630 ≤ n; omega) (by change n ≤ 1759; omega)
      ray1630 hs'
      (.inr ⟨68229,26,by decide,by omega,gain1630k26,by decide,by decide⟩)
  by_cases hn1500 : n ≤ 1549
  · exact r.probe_tight h hn (by omega) hk hl (table1500k28 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1500 ≤ n; omega) (by change n ≤ 1549; omega)
      ray1500 hs'
      (.inr ⟨70004,28,by decide,by omega,gain1500k28,by decide,by decide⟩)
  by_cases hn1550 : n ≤ 1629
  · exact r.probe_tight h hn (by omega) hk hl (table1550k28 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1550 ≤ n; omega) (by change n ≤ 1629; omega)
      ray1550 hs'
      (.inr ⟨70920,28,by decide,by omega,gain1550k28,by decide,by decide⟩)
  exact r.probe_tight h hn (by omega) hk hl (table1630k28 Y.card (by omega) (by omega))
    (by decide) (by decide) (by change 1630 ≤ n; omega) (by change n ≤ 1759; omega)
    ray1630 hs'
    (.inr ⟨72162,28,by decide,by omega,gain1630k28,by decide,by decide⟩)

theorem exact_1500 (hn : 1500 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_1500 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_1500 (hn : 1500 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_1500 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_1500 :
    ∀ n : ℕ, 1500 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_1500 hn).1,?_⟩
  exact fun _ h => (exact_1500 hn).2 (indexed_iff.mp h)

theorem erdos_272_outer :
    ∀ n : ℕ, 1 ≤ n → (n ≤ 10 ∨ 1500 ≤ n) → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn hor
  exact hor.elim (erdos_272_to_10 hn) (erdos_272_1500 n)

end
end Conjectures.Erdos272

