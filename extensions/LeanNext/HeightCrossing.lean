module

public import LeanNext.SevenBridge

/-!
Local ordinary-interval crossing estimate for the separator price
in paper/tex/large.tex, lg:separator. If a label separates two starts
on the left of the pivot, the earlier interval cannot extend a full
step bound beyond the later interval on the right. The dual estimate
uses endpoints on the right of the pivot.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightCrossing
open Finset
open scoped Classical
noncomputable section

variable {F A : Family} {S P I : Block} {a p y x z : ℤ} {d : ℕ}

private theorem in_core (one : (fringe S).card ≤ 1) (label : y ∈ fringe S)
    (hx : x ∈ S) (ne : x ≠ y) : x ∈ core S := by
  by_contra miss
  exact ne (card_le_one.mp one x (mem_sdiff.mpr ⟨hx,miss⟩) y label)

private theorem meet (hf : Good F) (hs : S ∈ F) (hiI : I ∈ F)
    (one : (fringe S).card ≤ 1) (label : y ∈ fringe S) (miss : y ∉ I) :
    ∃ t ∈ core S, lo I ≤ t ∧ t ≤ hi I := by
  have sy := (mem_sdiff.mp label).1
  have ne : S ≠ I := fun eq => miss (eq ▸ sy)
  obtain ⟨t,ht⟩ := (hf hs hiI ne).ne
  obtain ⟨st,it⟩ := mem_inter.mp ht
  exact ⟨t,in_core one label st (fun eq => miss (eq ▸ it)),lo_le it,le_hi it⟩

private theorem span (lp : Line P d) (len : 4 ≤ P.card) :
    lo P + 3*(d : ℤ) ≤ hi P := by
  have bound := mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ (P.card : ℤ)-1 by omega)
    (Int.natCast_nonneg d)
  rw [← lp.width] at bound
  omega

/-- A trace containing the label and two consecutive terms on one
side must have the core step. Its first step between those two terms
already lands in the core, since the label is outside that segment.
This would extend the longest progression through the label. -/
private theorem blocked (hf : Good F) (hs : S ∈ F) (hiI : I ∈ F) (li : Line I 1)
    (one : (fringe S).card ≤ 1) (label : y ∈ fringe S)
    (cx : x ∈ core S) (cz : z ∈ core S) (adj : z-x = (step (core S) : ℤ))
    (side : y < x ∨ z < y)
    (bounds : lo I ≤ y ∧ y ≤ hi I ∧ lo I ≤ x ∧ z ≤ hi I) : False := by
  obtain ⟨sy,out⟩ := mem_sdiff.mp label
  have hp := core_longest (show S.Nonempty from ⟨y,sy⟩)
  have lp := hp.ap.line
  have ep := lp.pos
  have lt : x < z := by omega
  have trace : AP (S ∩ I) := by
    by_cases eq : S = I
    · rw [eq,inter_self]
      exact li.ap
    exact hf hs hiI eq
  obtain ⟨f,lq⟩ := trace
  have ix : x ∈ S ∩ I :=
    mem_inter.mpr ⟨hp.sub cx,by rw [li.interval,mem_Icc]; omega⟩
  have iz : z ∈ S ∩ I :=
    mem_inter.mpr ⟨hp.sub cz,by rw [li.interval,mem_Icc]; omega⟩
  have iy : y ∈ S ∩ I :=
    mem_inter.mpr ⟨sy,by rw [li.interval,mem_Icc]; omega⟩
  have fp := lq.pos
  have small := lq.sep ix iz lt
  have nextC := in_core one label (mem_inter.mp (lq.next ix iz lt)).1 (by omega)
  have big := lp.sep cx nextC (by omega)
  have same : f = step (core S) := by omega
  rw [same] at lq
  exact out (hp.no_extend lp lq inter_subset_left cx ix iy)

theorem left (hf : Good F) (sub : A ⊆ F) (line : ∀ I ∈ A, Line I 1)
    (pivot : ∀ I ∈ A, p ∈ I) (start : ∃ I ∈ A, lo I = a)
    (finish : ∃ I ∈ A, lo I = p) (wide : a + 2*(d : ℤ) ≤ p)
    (hs : S ∈ F) (one : (fringe S).card ≤ 1) (len : 4 ≤ (core S).card)
    (small : step (core S) ≤ d) (label : y ∈ fringe S) (side : y < p)
    (I : Block) (hiI : I ∈ A) (J : Block) (hiJ : J ∈ A)
    (before : lo I ≤ y) (after : y < lo J) :
    hi I < hi J + (d : ℤ) := by
  by_contra! far
  obtain ⟨sy,out⟩ := mem_sdiff.mp label
  have lp := (core_longest (show S.Nonempty from ⟨y,sy⟩)).ap.line
  have ep := lp.pos
  have width := span lp len
  obtain ⟨t,ct,low,up⟩ := meet hf hs (sub hiJ) one label
    (fun h => after.not_ge (lo_le h))
  have last : hi (core S) = t := by
    have le := le_hi ct
    by_contra ne
    have succC := lp.next ct (hi_mem lp.ne) (by omega)
    exact blocked hf hs (sub hiI) (line I hiI) one label ct succC
      (by omega) (by omega) (by omega)
  obtain ⟨K,hk,kp⟩ := finish
  obtain ⟨u,cu,ku,_⟩ := meet hf hs (sub hk) one label
    (fun h => by have := lo_le h; omega)
  have ut := le_hi cu
  have prevC := lp.prev (lo_mem lp.ne) ct (by omega)
  have diff : t - (step (core S) : ℤ) ≠ y := fun eq => out (eq ▸ prevC)
  have cross : t - (step (core S) : ℤ) < y := by
    by_contra! ge
    exact blocked hf hs (sub hiI) (line I hiI) one label prevC ct
      (by omega) (by omega) (by omega)
  have prev2 := lp.prev (lo_mem lp.ne) prevC (by omega)
  obtain ⟨H,hh,ha⟩ := start
  have ph := le_hi (pivot H hh)
  exact blocked hf hs (sub hh) (line H hh) one label prev2 prevC
    (by omega) (by omega) (by omega)

theorem right (hf : Good F) (sub : A ⊆ F) (line : ∀ I ∈ A, Line I 1)
    (pivot : ∀ I ∈ A, p ∈ I) (start : ∃ I ∈ A, hi I = a)
    (finish : ∃ I ∈ A, hi I = p) (wide : p + 2*(d : ℤ) ≤ a)
    (hs : S ∈ F) (one : (fringe S).card ≤ 1) (len : 4 ≤ (core S).card)
    (small : step (core S) ≤ d) (label : y ∈ fringe S) (side : p < y)
    (I : Block) (hiI : I ∈ A) (J : Block) (hiJ : J ∈ A)
    (before : y ≤ hi I) (after : hi J < y) :
    lo J < lo I + (d : ℤ) := by
  by_contra! far
  obtain ⟨sy,out⟩ := mem_sdiff.mp label
  have lp := (core_longest (show S.Nonempty from ⟨y,sy⟩)).ap.line
  have ep := lp.pos
  have width := span lp len
  obtain ⟨t,ct,low,up⟩ := meet hf hs (sub hiJ) one label
    (fun h => after.not_ge (le_hi h))
  have first : lo (core S) = t := by
    have le := lo_le ct
    by_contra ne
    have prevC := lp.prev (lo_mem lp.ne) ct (by omega)
    exact blocked hf hs (sub hiI) (line I hiI) one label prevC ct
      (by omega) (by omega) (by omega)
  obtain ⟨K,hk,kp⟩ := finish
  obtain ⟨u,cu,_,ku⟩ := meet hf hs (sub hk) one label
    (fun h => by have := le_hi h; omega)
  have tu := lo_le cu
  have nextC := lp.next ct (hi_mem lp.ne) (by omega)
  have diff : t + (step (core S) : ℤ) ≠ y := fun eq => out (eq ▸ nextC)
  have cross : y < t + (step (core S) : ℤ) := by
    by_contra! ge
    exact blocked hf hs (sub hiI) (line I hiI) one label ct nextC
      (by omega) (by omega) (by omega)
  have next2 := lp.next nextC (hi_mem lp.ne) (by omega)
  obtain ⟨H,hh,ha⟩ := start
  have ph := lo_le (pivot H hh)
  exact blocked hf hs (sub hh) (line H hh) one label nextC next2
    (by omega) (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.HeightCrossing
