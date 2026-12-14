module

public import Conjectures.Erdos272.WideRows
public import Conjectures.Erdos272.RayErrorsRegular
public import Conjectures.Erdos272.PairRayIntervals
public import Conjectures.Erdos272.ReserveGridPure
public import Conjectures.Erdos272.DominantWeighted
public import Conjectures.Erdos272.DominantNumbers
public import Conjectures.Erdos272.Statement

/-! The exact answer to Erdős 272 for every board of size at least 5,000. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint

/-- The sharp upper bound with an explicit small cutoff. -/
theorem bound_5000 (hn : 5000 ≤ n) (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,wit⟩ := exists_witness hf hb (by omega) hm hs
  obtain ⟨a,lim⟩ := wit.agrees hn
  have hr := regular5000 hf hb hn
  have hd := wit.divide
  by_cases hh : 25*B.card ≤ n
  · have hu := lim.small hn hh wit.two hr
    have ht := wit.tiny_small
    have hw := wit.rooted_bound
    unfold szabo base
    omega
  by_cases hl : 4*B.card < 3*n
  · have hp := PairRay.rooted hf hb wit.point wit.misses
    have ht := wit.tiny_large (by omega)
    obtain ⟨hu,hv⟩ := estimates lim hn wit.two
    have hr' := hr.trans (Nat.mul_le_mul_right (n^2) (by decide : 1650 ≤ 1660))
    have hw := Dominant.weighted hf hb wit.point hn wit.lower (ReserveGrid.exists_pure hn)
    have ha := Dominant.numeric hn (le_of_not_ge hh) hl hr' hp hu hv hw
    unfold szabo base
    omega
  exact PairRay.three_quarters hf hb wit.point (fun S hs => by
    have := wit.lower S hs
    omega)

theorem exact_5000 (hn : 5000 ≤ n) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (szabo_lower (by omega)),?_⟩
  intro k hk
  obtain ⟨F,hb,hf,rfl⟩ := realizable_iff.mp hk
  exact (bound_5000 hn hf hb).trans_eq (szabo_eq (by omega))

theorem maximum_5000 (hn : 5000 ≤ n) : maximum n = n.choose 2 + (n+3)/4 :=
  (exact_5000 hn).csSup_eq

/-- The largest t, stated directly without any project-specific definitions. -/
theorem erdos_272_5000 :
    ∀ n : ℕ, 5000 ≤ n → IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  intro n hn
  refine ⟨indexed_iff.mpr (exact_5000 hn).1,?_⟩
  exact fun _ h => (exact_5000 hn).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
