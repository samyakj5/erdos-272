module

public import Conjectures.Erdos272.Banyan575
public import Conjectures.Erdos272.Thorn575
public import Conjectures.Erdos272.OakMidPrices
public import Conjectures.Erdos272.Crest575
public import Conjectures.Erdos272.CrestExtra
public import Conjectures.Erdos272.SixThirtyTwo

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

theorem bound_575 (hn : 575 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hM : 632 ≤ n
  · exact bound_632 hM hf hb
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  have hu : n ≤ 631 := by omega
  by_cases hh : 10000*B.card ≤ 790*n
  case neg => exact h.dominant575 hn hu (by omega)
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hs' : 10000*B.card ≤ 640*n
  case neg =>
    apply Oak.middle575 h r hn hu h₂ hk (by omega) hh
    intro hY hB
    exact r.thorn575 h hn hu hY (by omega) hB (by omega)
  by_cases hl : B.card*5 ≤ Y.card*8
  · exact r.crest575 h hn hu hk hl hs' h₂
  by_cases hy : Y.card < 5
  · exact Oak.little h r hn hu (by omega) h₂ (by omega : B.card ≤ 40)
      (Nat.pow_le_pow_left (show Y.card-1 ≤ 3 by omega) 2)
      (Oak.few_sound Oak.few40 hn (by omega))
  by_cases hy' : Y.card = 5
  · by_cases he : B.card ≤ 29
    · exact Oak.little h r hn hu (by omega) h₂ he
        (by rw [hy'];decide : (Y.card-1)^2 ≤ 16) (Oak.few_sound Oak.few29 hn (by omega))
    exact r.thorn575 h hn hu (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  by_cases he : 10 ≤ Y.card ∧ Y.card ≤ 18 ∧ B.card ≤ 29 ∧ B.card ≤ 2*Y.card
  · exact r.crest_extra h hn hu hk he.2.2.2 he.2.2.1 he.1 he.2.1
  exact r.banyan575 h hn hu (by omega) hs' (by omega) he

theorem exact_575 (hn : 575 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_575 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_575 (hn : 575 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_575 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_575 :
    ∀ n : ℕ, 575 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_575 hn).1,?_⟩
  exact fun _ h => (exact_575 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272

