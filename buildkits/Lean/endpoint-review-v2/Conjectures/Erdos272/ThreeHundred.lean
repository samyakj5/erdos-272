module

public import Conjectures.Erdos272.ThreeSixtyNine
public import Conjectures.Erdos272.BirchHeight
public import Conjectures.Erdos272.CragSmall
public import Conjectures.Erdos272.CragEight
public import Conjectures.Erdos272.LagoonEight
public import Conjectures.Erdos272.LagoonNine
public import Conjectures.Erdos272.LagoonEighteen
public import Conjectures.Erdos272.SeasonSixteen
public import Conjectures.Erdos272.Breakwater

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

theorem bound_300 (hn : 300 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 369 ≤ n
  · exact bound_369 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  have hu : n ≤ 368 := by omega
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases h7 : Y.card ≤ 7
  · by_cases hB : B.card ≤ 2*Y.card
    · exact r.lagoonEight h hn hu hk hB (by omega) (by omega)
    exact Crag.lowSeven h r hn hu h₂ h7 (by omega)
  by_cases h8 : Y.card = 8
  · by_cases hB : B.card ≤ 8
    · exact r.lagoonEight h hn hu hk (by omega) (by omega) (by omega)
    exact Crag.eight h r hn hu h8 (by omega)
  by_contra! hbad
  obtain ⟨_,h6,h10,h14,_⟩ := Birch.height h r h₂ hk hn hu hbad
  apply hbad.not_ge
  by_cases h9 : Y.card = 9
  · exact r.lagoonNine h hn hu hk h9 (h6 (by omega))
  by_cases h18 : 18 ≤ Y.card
  · exact r.lagoonEighteen h hn hu hk h18 (h14 (by omega))
  by_cases h16 : 16 ≤ Y.card
  · exact r.seasonSixteen h hn hu hk h16 (by omega) (h14 (by omega))
  exact r.breakwater h hn hu hk (by omega) (by omega) (h10 (by omega)) h14

theorem exact_300 (hn : 300 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_300 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_300 (hn : 300 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_300 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_300 :
    ∀ n : ℕ, 300 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_300 hn).1,?_⟩
  exact fun _ h => (exact_300 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272



