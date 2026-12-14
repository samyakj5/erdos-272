module

public import Conjectures.Erdos272.TwoThousand
public import Conjectures.Erdos272.LiteApply
public import Conjectures.Erdos272.LiteTable18002
public import Conjectures.Erdos272.LiteTable180017
public import Conjectures.Erdos272.LiteTable180021
public import Conjectures.Erdos272.LiteTable180024
public import Conjectures.Erdos272.LiteTable180027
public import Conjectures.Erdos272.LiteTable180028
public import Conjectures.Erdos272.LiteTable180030
public import Conjectures.Erdos272.LiteTable185024
public import Conjectures.Erdos272.LiteTable185027
public import Conjectures.Erdos272.LiteTable190024
public import Conjectures.Erdos272.LiteTable190027

/-! The unrestricted maximum on every board with at least 1,800 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Lite

theorem bound_1800 (hn : 1800 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 2000 ≤ n
  · exact bound_2000 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  by_cases hh : 25*B.card ≤ 2*n
  case neg => exact h.dominant_given (by omega) (by omega) (regular1800 h.good h.inside hn (by omega)) (by omega)
  by_cases hs' : 25*B.card ≤ n
  case neg => exact h.middle_given (by omega) (regular1800 h.good h.inside hn (by omega)) (by omega) hh
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hl : B.card ≤ 2*Y.card
  case neg => exact r.lite_separate h hn (by omega) hs' (by omega)
  by_cases h2 : Y.card ≤ 16
  · exact r.lite_tight h hn (by omega) hk hl (table18002 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1800 ≤ n; omega) (by change n ≤ 1999; omega)
      (by decide) (by decide) (by decide) hs'
      (.inl (by decide))
  by_cases h17 : Y.card ≤ 20
  · exact r.lite_tight h hn (by omega) hk hl (table180017 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1800 ≤ n; omega) (by change n ≤ 1999; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨48500,17,by decide,by omega,gain180017,by decide,by decide⟩)
  by_cases h21 : Y.card ≤ 23
  · exact r.lite_tight h hn (by omega) hk hl (table180021 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1800 ≤ n; omega) (by change n ≤ 1999; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨58500,21,by decide,by omega,gain180021,by decide,by decide⟩)
  by_cases h30 : 30 ≤ Y.card
  · exact r.lite_tight h hn (by omega) hk hl (table180030 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1800 ≤ n; omega) (by change n ≤ 1999; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨77500,30,by decide,by omega,gain180030,by decide,by decide⟩)
  by_cases h1 : n ≤ 1849
  · by_cases h24 : Y.card ≤ 26
    · exact r.lite_tight h hn (by omega) hk hl (table180024 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1800 ≤ n; omega) (by change n ≤ 1849; omega)
        (by decide) (by decide) (by decide) hs'
        (.inr ⟨65500,24,by decide,by omega,gain180024,by decide,by decide⟩)
    by_cases h27 : Y.card ≤ 27
    · exact r.lite_tight h hn (by omega) hk hl (table180027 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1800 ≤ n; omega) (by change n ≤ 1849; omega)
        (by decide) (by decide) (by decide) hs'
        (.inr ⟨72000,27,by decide,by omega,gain180027,by decide,by decide⟩)
    exact r.lite_tight h hn (by omega) hk hl (table180028 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1800 ≤ n; omega) (by change n ≤ 1849; omega)
        (by decide) (by decide) (by decide) hs'
        (.inr ⟨74100,28,by decide,by omega,gain180028,by decide,by decide⟩)
  by_cases h3 : n ≤ 1899
  · by_cases h24 : Y.card ≤ 26
    · exact r.lite_tight h hn (by omega) hk hl (table185024 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1850 ≤ n; omega) (by change n ≤ 1899; omega)
        (by decide) (by decide) (by decide) hs'
        (.inr ⟨66500,24,by decide,by omega,gain185024,by decide,by decide⟩)
    exact r.lite_tight h hn (by omega) hk hl (table185027 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1850 ≤ n; omega) (by change n ≤ 1899; omega)
        (by decide) (by decide) (by decide) hs'
        (.inr ⟨73200,27,by decide,by omega,gain185027,by decide,by decide⟩)
  by_cases h24 : Y.card ≤ 26
  · exact r.lite_tight h hn (by omega) hk hl (table190024 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1900 ≤ n; omega) (by change n ≤ 1999; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨67200,24,by decide,by omega,gain190024,by decide,by decide⟩)
  exact r.lite_tight h hn (by omega) hk hl (table190027 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1900 ≤ n; omega) (by change n ≤ 1999; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨73800,27,by decide,by omega,gain190027,by decide,by decide⟩)

theorem exact_1800 (hn : 1800 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_1800 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_1800 (hn : 1800 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_1800 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_1800 :
    ∀ n : ℕ, 1800 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_1800 hn).1,?_⟩
  exact fun _ h => (exact_1800 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
