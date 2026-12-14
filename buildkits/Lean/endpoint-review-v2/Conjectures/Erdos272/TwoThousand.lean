module

public import Conjectures.Erdos272.TwoThousandTwoHundred
public import Conjectures.Erdos272.MillApply
public import Conjectures.Erdos272.MillDominantGiven
public import Conjectures.Erdos272.MillDominantMiddle
public import Conjectures.Erdos272.MillGains
public import Conjectures.Erdos272.MillTableK2
public import Conjectures.Erdos272.MillTableK18
public import Conjectures.Erdos272.MillTableK24
public import Conjectures.Erdos272.MillTableK27
public import Conjectures.Erdos272.MillTableK30

/-! The unrestricted maximum for every board of size at least 2,000. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Mill

theorem bound_2000 (hn : 2000 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 2200 ≤ n
  · exact bound_2200 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  by_cases hh : 25*B.card ≤ 2*n
  case neg => exact h.dominant_given (by omega) (by omega) (h.regular2000 hn) (by omega)
  by_cases hs' : 25*B.card ≤ n
  case neg => exact h.middle_given (by omega) (h.regular2000 hn) (by omega) hh
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hl : B.card ≤ 2*Y.card
  case neg => exact r.mill_separate h hn (by omega) hs' (by omega)
  by_cases hy2 : Y.card ≤ 17
  · exact r.mill_tight h hn (by omega) hk hl (tableK2 Y.card (by omega) (by omega))
      (by decide) (by decide) hn (by change n ≤ 2199; omega)
      (by decide) (by decide) (by decide) hs'
      (.inl (by decide))
  by_cases hy18 : Y.card ≤ 23
  · exact r.mill_tight h hn (by omega) hk hl (tableK18 Y.card (by omega) (by omega))
      (by decide) (by decide) hn (by change n ≤ 2199; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨53000,18,by decide,by omega,mill18,by decide,by decide⟩)
  by_cases hy24 : Y.card ≤ 26
  · exact r.mill_tight h hn (by omega) hk hl (tableK24 Y.card (by omega) (by omega))
      (by decide) (by decide) hn (by change n ≤ 2199; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨68000,24,by decide,by omega,mill24,by decide,by decide⟩)
  by_cases hy27 : Y.card ≤ 29
  · exact r.mill_tight h hn (by omega) hk hl (tableK27 Y.card (by omega) (by omega))
      (by decide) (by decide) hn (by change n ≤ 2199; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨74500,27,by decide,by omega,mill27,by decide,by decide⟩)
  exact r.mill_tight h hn (by omega) hk hl (tableK30 Y.card (by omega) (by omega))
      (by decide) (by decide) hn (by change n ≤ 2199; omega)
      (by decide) (by decide) (by decide) hs'
      (.inr ⟨81000,30,by decide,by omega,mill30,by decide,by decide⟩)

theorem exact_2000 (hn : 2000 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_2000 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_2000 (hn : 2000 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_2000 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_2000 :
    ∀ n : ℕ, 2000 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_2000 hn).1,?_⟩
  exact fun _ h => (exact_2000 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
