module

public import Conjectures.Erdos272.AcornCost
public import Conjectures.Erdos272.ReserveGridOrientation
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

theorem ordinary_reverse (n : ℕ) (F : Family) :
    WorstPoint.ordinary (reflect n F) = reflect n (WorstPoint.ordinary F) := by
  unfold WorstPoint.ordinary
  rw [regular_reverse]
  ext S
  rw [mem_byStep,mem_reflect,mem_reflect,mem_byStep]
  by_cases h : reflected n S ∈ regular F
  · obtain ⟨-,hp,hl⟩ := mem_regular.mp h
    rw [reflected_card] at hl
    rw [((ap_reverse n S).mp hp).line.reverse n |>.step_eq (by rw [reflected_card]; omega)]
  · simp [h]

theorem acorn_both (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 3 ≤ n) (hu : n ≤ 999) (ht0 : 1 ≤ t) (hfee : 9324 ≤ fee 1)
    (ht : t ≤ 12) (ht' : t ≤ n) (hA : Limited F c t)
    (hp : ∀ d ∈ Icc 1 n, RootedEstimate n d (cost d))
    (hm : ∀ d ∈ Icc 1 t, MixedEstimate n d (fee d))
    (hbal : ∀ (F : Family) (c : ℤ), Good F → Inside n F → c ∈ board n →
      Limited F c t → Balance n F c) :
    20*(source F c).card + 21*(regular F).card + (WorstPoint.ordinary F).card ≤
      20*(n-1).choose 2 + (∑ d ∈ Icc 1 n, cost d) + (∑ d ∈ Icc 1 t, fee d) + 7176 := by
  rcases orientation hf n c with hr|hr
  · exact acorn_right hf hb hc hn hu ht0 hfee ht ht' hA hr hp hm (hbal F c hf hb hc hA)
  · have h := acorn_right (hf.reverse n) hb.reverse (mirror_board.mpr hc) hn hu ht0 hfee ht ht'
      (hA.reverse n) hr hp hm
      (hbal _ _ (hf.reverse n) hb.reverse (mirror_board.mpr hc) (hA.reverse n))
    rwa [source_reverse,regular_reverse,ordinary_reverse,reflect_card,reflect_card,reflect_card] at h

variable {k : ℕ}

theorem weighted_acorn (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 551 ≤ n) (hu : n ≤ 999) (ht0 : 1 ≤ k) (ht : k ≤ 12) (hL : Limited F c k) :
    20*(crooked (through F c)).card + 21*(regular F).card + (WorstPoint.ordinary F).card ≤
      20*(n-1).choose 2 + 11*n + fineTotal k + 7176 := by
  obtain ⟨u,hpure,hs⟩ := exists_pure_tight (n:=n)
  have h1 := acorn_both (fee := fun d => Refined.price d) hf hb hc (by omega) hu ht0 (by decide +kernel) ht (by omega)
    hL hpure
    (fun _ hd => mixed551 hn hu (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans ht))
    (fun _ _ hf' hb' hc' => balance hf' hb' hc' (by omega) ht)
  unfold source at h1
  unfold fineTotal
  omega

end ReserveGrid

end
end Conjectures.Erdos272

