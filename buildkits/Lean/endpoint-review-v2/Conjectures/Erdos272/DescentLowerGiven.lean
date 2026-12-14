module

public import Conjectures.Erdos272.DescentLowerList
public import Conjectures.Erdos272.DescentLowerRows
public import Conjectures.Erdos272.DescentIntervals

/-! The high-witness argument for finite bands, with a supplied regular estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint
open ReserveGrid Dominant
variable {n N s : ℕ} {F : Family} {B : Block} {c : ℤ} {fee : ℕ → ℕ} {zs : List Slab}

theorem Witness.lower_given (wit : Witness F n c B) (hn0 : 632 ≤ N) (hn : N ≤ n)
    (htoll : PairRay.Descent.total n * 1000000 ≤ s*n^2)
    (hz : slabs fee N s 800 zs = true)
    (hweighted : ∀ k : ℕ, k ≤ 12 → Limited F c k →
      20*(crooked (through F c)).card + 21*(regular F).card ≤
        20*(n-1).choose 2 + 11*n + fee k)
    (hmono : ∀ {j k : ℕ}, j ≤ k → fee j ≤ fee k)
    (hr : 4000*(regular F).card+1000*Holes.deficit n (ordinary F) ≤ 1664*n^2)
    (hh : 2*n < 25*B.card) : F.card ≤ szabo n := by
  have hf := wit.good
  have hb := wit.inside
  by_cases hl : 4*B.card < 3*n
  · by_contra! hbad
    obtain ⟨a,lim⟩ := wit.data
    have hd := wit.divide
    have hp := PairRay.rooted hf hb wit.point wit.misses
    have ht := wit.tiny_large (by omega)
    have hh' : 0 < B.card-1 := by omega
    have hk : (n-1)/(B.card-1) ≤ 12 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh').mpr (by omega))
    have hw := hweighted _ hk (Dominant.limited hb wit.lower hh')
    have h0 (hs : 2*n ≤ 3*B.card) : Limited F c 0 := by
      intro I hi
      exact (hbad.not_ge (PairRay.large_interval hf hb wit.point (fun S hS => by
        have := wit.lower S hS
        omega) hi)).elim
    have ha := slabs_sound (by omega : 0 < N) hn hl wit.two hr hp
      ⟨(fun hk' => tangent_lower lim (by omega) wit.two hk' htoll),
       absolute_lower lim (by omega) wit.two htoll⟩
      (fun _ he => hw.trans (Nat.add_le_add_left (hmono he) _))
      (fun hs => hweighted _ (by decide) (h0 hs))
      (by omega : 800*n < 10000*B.card) hz
    unfold szabo base at hbad
    omega
  exact PairRay.three_quarters hf hb wit.point (fun S hs => by
    have := wit.lower S hs
    omega)

end WorstPoint
end
end Conjectures.Erdos272
