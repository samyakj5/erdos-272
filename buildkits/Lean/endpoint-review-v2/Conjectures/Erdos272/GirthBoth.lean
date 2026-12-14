module

public import Conjectures.Erdos272.GirthCost
public import Conjectures.Erdos272.CoprimeBoth
public import Conjectures.Erdos272.DescentFineWeighted

/-! The heavier step-one charge is independent of the choice of orientation. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {F : Family} {n t : ℕ} {c : ℤ} {cost fee : ℕ → ℕ}

open scoped Classical

theorem girth_both (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 3 ≤ n) (hu : n ≤ 574) (ht0 : 1 ≤ t) (hfee : 1350 ≤ fee 1)
    (ht : t ≤ 12) (ht' : t ≤ n) (hA : Limited F c t)
    (hp : ∀ d ∈ Icc 1 n, RootedEstimate n d (cost d))
    (hm : ∀ d ∈ Icc 1 t, MixedEstimate n d (fee d))
    (hbal : ∀ (F : Family) (c : ℤ), Good F → Inside n F → c ∈ board n →
      Limited F c t → Balance n F c) :
    20*(source F c).card + 21*(regular F).card + 3*(WorstPoint.ordinary F).card ≤
      20*(n-1).choose 2 + (∑ d ∈ Icc 1 n, cost d) + (∑ d ∈ Icc 1 t, fee d) + 7050 := by
  rcases orientation hf n c with hr|hr
  · exact girth_right hf hb hc hn hu ht0 hfee ht ht' hA hr hp hm (hbal F c hf hb hc hA)
  · have h := girth_right (hf.reverse n) hb.reverse (mirror_board.mpr hc) hn hu ht0 hfee ht ht'
      (hA.reverse n) hr hp hm
      (hbal _ _ (hf.reverse n) hb.reverse (mirror_board.mpr hc) (hA.reverse n))
    rwa [source_reverse,regular_reverse,ordinary_reverse_plane,reflect_card,reflect_card,reflect_card] at h

variable {k : ℕ}

theorem weighted_girth (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 244 ≤ n) (hu : n ≤ 574) (ht0 : 1 ≤ k) (ht : k ≤ 12) (hL : Limited F c k) :
    20*(crooked (through F c)).card + 21*(regular F).card + 3*(WorstPoint.ordinary F).card ≤
      20*(n-1).choose 2 + 11*n + planeTotal k + 7050 := by
  obtain ⟨u,hpure,hs⟩ := exists_pure_tight (n:=n)
  have h1 := girth_both (fee := fun _ => 1350) hf hb hc (by omega) hu ht0 (by decide +kernel) ht (by omega)
    hL hpure
    (fun _ hd => mixedPlane hu (mem_Icc.mp hd).1)
    (fun _ _ hf' hb' hc' => Once.balance hf' hb' hc' (by omega) ht)
  unfold source at h1
  unfold planeTotal
  omega

end ReserveGrid

end
end Conjectures.Erdos272



