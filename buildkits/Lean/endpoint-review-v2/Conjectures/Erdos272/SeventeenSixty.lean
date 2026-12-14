module

public import Conjectures.Erdos272.EighteenHundred
public import Conjectures.Erdos272.FineApply
public import Conjectures.Erdos272.FineTable17602
public import Conjectures.Erdos272.FineTable176017
public import Conjectures.Erdos272.FineTable176021
public import Conjectures.Erdos272.FineTable176024
public import Conjectures.Erdos272.FineTable176026
public import Conjectures.Erdos272.FineTable176027
public import Conjectures.Erdos272.FineTable176028
public import Conjectures.Erdos272.FineTable176030
public import Conjectures.Erdos272.FineTable177027
public import Conjectures.Erdos272.FineTable178027
public import Conjectures.Erdos272.FineTable178028

/-! The exact maximum for every board of size at least 1,760. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Lite

theorem bound_1760 (hn : 1760 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 1800 ≤ n
  · exact bound_1800 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  by_cases hh : 25*B.card ≤ 2*n
  case neg => exact h.dominant_given (by omega) (by omega) (regular1760 h.good h.inside hn (by omega)) (by omega)
  by_cases hs' : 25*B.card ≤ n
  case neg => exact h.middle_given (by omega) (regular1760 h.good h.inside hn (by omega)) (by omega) hh
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hl : B.card ≤ 2*Y.card
  case neg => exact r.fine_separate h hn (by omega) hs' (by omega)
  by_cases h2 : Y.card ≤ 16
  · exact r.fine_tight h hn (by omega) hk hl (table17602 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1760 ≤ n; omega) (by change n ≤ 1799; omega)
      (by decide) (by decide) (by decide) hs'
      (.inl (by decide))
  by_cases h17 : Y.card ≤ 20
  · exact r.fine_tight h hn (by omega) hk hl (table176017 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1760 ≤ n; omega) (by change n ≤ 1799; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨48708,17,by decide,by omega,gain176017,by decide,by decide⟩)
  by_cases h21 : Y.card ≤ 23
  · exact r.fine_tight h hn (by omega) hk hl (table176021 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1760 ≤ n; omega) (by change n ≤ 1799; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨58768,21,by decide,by omega,gain176021,by decide,by decide⟩)
  by_cases h24 : Y.card ≤ 25
  · exact r.fine_tight h hn (by omega) hk hl (table176024 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1760 ≤ n; omega) (by change n ≤ 1799; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨65733,24,by decide,by omega,gain176024,by decide,by decide⟩)
  by_cases h26 : Y.card ≤ 26
  · exact r.fine_tight h hn (by omega) hk hl (table176026 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1760 ≤ n; omega) (by change n ≤ 1799; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨70072,26,by decide,by omega,gain176026,by decide,by decide⟩)
  by_cases h30 : 30 ≤ Y.card
  · exact r.fine_tight h hn (by omega) hk hl (table176030 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1760 ≤ n; omega) (by change n ≤ 1799; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨77959,30,by decide,by omega,gain176030,by decide,by decide⟩)
  by_cases h27 : Y.card ≤ 27
  · by_cases h1 : n ≤ 1769
    · exact r.fine_tight h hn (by omega) hk hl (table176027 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1760 ≤ n; omega) (by change n ≤ 1769; omega)
        (by decide) (by decide) (by decide) hs'
        (.inr ⟨72147,27,by decide,by omega,gain176027,by decide,by decide⟩)
    by_cases h2a : n ≤ 1779
    · exact r.fine_tight h hn (by omega) hk hl (table177027 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1770 ≤ n; omega) (by change n ≤ 1779; omega)
        (by decide) (by decide) (by decide) hs'
        (.inr ⟨72368,27,by decide,by omega,gain177027,by decide,by decide⟩)
    exact r.fine_tight h hn (by omega) hk hl (table178027 Y.card (by omega) (by omega))
        (by decide) (by decide) (by change 1780 ≤ n; omega) (by change n ≤ 1799; omega)
        (by decide) (by decide) (by decide) hs'
        (.inr ⟨72749,27,by decide,by omega,gain178027,by decide,by decide⟩)
  by_cases h1 : n ≤ 1779
  · exact r.fine_tight h hn (by omega) hk hl (table176028 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1760 ≤ n; omega) (by change n ≤ 1779; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨74147,28,by decide,by omega,gain176028,by decide,by decide⟩)
  exact r.fine_tight h hn (by omega) hk hl (table178028 Y.card (by omega) (by omega))
      (by decide) (by decide) (by change 1780 ≤ n; omega) (by change n ≤ 1799; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨74757,28,by decide,by omega,gain178028,by decide,by decide⟩)

theorem exact_1760 (hn : 1760 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_1760 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_1760 (hn : 1760 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_1760 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_1760 :
    ∀ n : ℕ, 1760 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_1760 hn).1,?_⟩
  exact fun _ h => (exact_1760 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
