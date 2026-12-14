module

public import LeanNext.ADCoreDeficit
public import LeanNext.ADSegment

/-! paper/tex/pairs.tex, Proposition prop:pairs-long. A further
nonedge count inside the common interval of the ordinary avoiders.
Alternate adjacent pairs from the left and right. The growing
centred segment pays for deletion of all earlier chosen points. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADCoreMissed
open Finset WorstPoint CoverGraph UnequalOpenings ADCoreDeficit
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B Y H K S J : Block} {n p b r i j : ℕ} {c u x y a z : ℤ}

def pairStart (a z : ℤ) (i : ℕ) := if i%2 = 0 then a+i else z-i

theorem inside (hi : i < (Icc a z).card/2) :
    a ≤ pairStart a z i ∧ pairStart a z i + 1 ≤ z ∧
    a + i ≤ pairStart a z i + 1 ∧ pairStart a z i + i ≤ z := by
  rw [Int.card_Icc] at hi
  unfold pairStart
  split <;> omega

theorem apart (hi : i < (Icc a z).card/2) (hj : j < (Icc a z).card/2)
    (hx : x ∈ Icc (pairStart a z i) (pairStart a z i + 1))
    (hy : y ∈ Icc (pairStart a z j) (pairStart a z j + 1)) (eq : x = y) : i = j := by
  rw [Int.card_Icc] at hi hj
  rw [mem_Icc,pairStart] at hx hy
  split_ifs at hx hy <;> omega

def pool (F : Family) (n : ℕ) (c : ℤ) (H K : Block) :=
  (links c (board n)).filter fun e =>
    (e.1 ∈ Icc (lo H) (hi K) ∨ e.2 ∈ Icc (lo H) (hi K)) ∧ ¬ adj F n c e.1 e.2

theorem extra (F : Family) (n : ℕ) (c : ℤ) (H K : Block) :
    Extra F n c H K (pool F n c H K) :=
  ⟨filter_subset ..,fun _ he => (mem_filter.mp he).2.1,fun _ he => (mem_filter.mp he).2.2⟩

theorem tie_eq {x y x' y' : ℤ} (h : tie x y = tie x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [tie] at a b
  omega

theorem forbidden (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (hs : S ∈ avoids F c) (hx : x ∈ Icc (lo H) (hi K)) (mx : x ∉ S)
    (hy : y ∈ (board n).erase c) (my : y ∉ S) (ne : x ≠ y) :
    tie x y ∈ pool F n c H K := by
  have tx := ADCoreDeficit.core_sub f f.last hx
  have boardX : x ∈ (board n).erase c := mem_erase.mpr
    ⟨fun e => (mem_avoids.mp f.last).2 (e ▸ tx),w.inside (ordinary_sub _ _ f.last) tx⟩
  refine mem_filter.mpr ⟨tie_mem boardX hy ne,?_⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · simp only [tie,min_eq_left lt.le,max_eq_right lt.le]
    exact ⟨.inl hx,fun h => (avoider_cover w hs h).elim mx my⟩
  simp only [tie,min_eq_right gt.le,max_eq_left gt.le]
  exact ⟨.inr hx,fun h => (avoider_cover w hs h).elim my mx⟩

def segment (x : ℤ) (r i : ℕ) := Icc (x-((r+i-1:ℕ):ℤ)) (x+((r+i-1:ℕ):ℤ))

theorem segment_sub (hj : J ∈ avoids (ordinary F) c)
    (left : lo J ≤ lo H - r) (right : hi K + r ≤ hi J)
    (idx : i < (Icc (lo H) (hi K)).card/2)
    (hx : x ∈ Icc (pairStart (lo H) (hi K) i) (pairStart (lo H) (hi K) i+1)) :
    segment x r i ⊆ J := by
  have := inside idx
  rw [mem_Icc] at hx
  intro y hy
  have := mem_Icc.mp hy
  rw [(ordinary_line hj).interval,mem_Icc]
  omega

/-- One chosen point from each pair is missed by a row avoiding c.
The chosen points are ordered so that the available radius grows
by at least one for each earlier point, up to an additive one. -/
theorem count (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (big : szabo n < F.card) (hj : J ∈ avoids (ordinary F) c)
    (left : lo J ≤ lo H - r) (right : hi K + r ≤ hi J) :
    ((Icc (lo H) (hi K)).card/2)*(r-2) ≤ (pool F n c H K).card := by
  let C := Icc (lo H) (hi K)
  let I := range (C.card/2)
  let y := pairStart (lo H) (hi K)
  have core : C ⊆ board n :=
    (ADCoreDeficit.core_sub f f.last).trans (w.inside (ordinary_sub _ _ f.last))
  have select (i : ℕ) (hi : i ∈ I) :
      ∃ x ∈ Icc (y i) (y i+1), ∃ S ∈ avoids F c, x ∉ S := by
    have h := inside (mem_range.mp hi)
    unfold y
    exact ADSegment.missing w big (core (mem_Icc.mpr ⟨h.1,by omega⟩))
      (core (mem_Icc.mpr ⟨by omega,h.2.1⟩))
  choose! X hx T ht miss using select
  let fresh := fun i => (segment (X i) r i \ T i) \ ((range (i+1)).image X)
  let E := fun i => (fresh i).image (tie (X i))
  have seg (i : ℕ) (hi : i ∈ I) : segment (X i) r i ⊆ J :=
    segment_sub hj left right (mem_range.mp hi) (hx i hi)
  have sub (i : ℕ) (hi : i ∈ I) : E i ⊆ pool F n c H K := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    obtain ⟨hz,hm⟩ := mem_sdiff.mp hz
    have mem := seg i hi hz
    have kept : z ∈ (board n).erase c := mem_erase.mpr
      ⟨fun eq => (mem_avoids.mp hj).2 (eq ▸ mem),w.inside (ordinary_sub _ _ hj) mem⟩
    have cen : X i ∈ C := by
      have h := inside (mem_range.mp hi)
      have h' := mem_Icc.mp (hx i hi)
      unfold y at h'
      exact mem_Icc.mpr (by omega)
    exact forbidden w f (ht i hi) cen (miss i hi) kept hm
      (fun eq => hn (mem_image.mpr ⟨i,mem_range.mpr (by omega),eq⟩))
  have unique (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (e : Pair)
      (he : e ∈ E i) (he' : e ∈ E j) : i = j := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨z',hz',eq⟩ := mem_image.mp he'
    rcases tie_eq eq with direct|swap
    · exact apart (mem_range.mp hi) (mem_range.mp hj) (hx i hi) (hx j hj) direct.1.symm
    rcases le_total i j with le|le
    · exact ((mem_sdiff.mp hz').2 (mem_image.mpr ⟨i,mem_range.mpr (by omega),swap.2.symm⟩)).elim
    exact ((mem_sdiff.mp hz).2 (mem_image.mpr ⟨j,mem_range.mpr (by omega),swap.1⟩)).elim
  have size (i : ℕ) (hi : i ∈ I) : r-2 ≤ (E i).card := by
    have inject : Function.Injective (tie (X i)) := by
      intro a b h
      rcases tie_eq h with h|h <;> omega
    have count : (E i).card = (fresh i).card := card_image_of_injective _ inject
    have loss : ((range (i+1)).image X).card ≤ i+1 := by
      exact card_image_le.trans_eq (card_range _)
    have tally := ADSegment.holes w hj (t := r+i-1) (x := X i) (seg i hi) (ht i hi) (miss i hi)
    have removal := card_le_card_sdiff_add_card (s := segment (X i) r i \ T i)
      (t := (range (i+1)).image X)
    change r+i-1 ≤ (segment (X i) r i \ T i).card at tally
    unfold fresh at count
    omega
  have h := count_pack E sub unique (r-2) size
  unfold I at h
  rw [card_range] at h
  exact h

end
end Conjectures.Erdos272.Middle.ADCoreMissed
