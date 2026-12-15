module

public import LeanNext.GramBridgePool

/-!
A residue restriction on the grid counts in Lemma lg:denominator and
Proposition lg:high of paper/tex/large.tex. With r points off a residue,
a mixed line has length at most 2r+1. At equality both endpoints are
on the residue and the two next points are exactly the endpoints of
the off-residue set. When r ≥ 2 these determine the whole line.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightFifteenThreeWire
open Finset
open TotientTail (grids mem_grids)
open scoped Classical
noncomputable section

variable {X U P Q R : Block} {a : ℤ} {d r j : ℕ}

def residue (X : Block) (d : ℕ) (a : ℤ) := X.filter fun x => (d:ℤ) ∣ x-a

private theorem isolated (eq : U = residue X d a)
    (hq : Q ∈ grids X j \ grids U j) {u v : ℤ} (hu : u ∈ U) (hv : v ∈ U)
    (qu : u ∈ Q) : v-u ≠ (step Q:ℤ) := by
  intro same
  obtain ⟨qx,out⟩ := mem_sdiff.mp hq
  obtain ⟨sub,sz,ap⟩ := mem_grids.mp qx
  rw [eq] at hu hv
  have left := (mem_filter.mp hu).2
  have right := (mem_filter.mp hv).2
  have dv : (d:ℤ) ∣ (step Q:ℤ) := by
    rw [← same,show v-u = (v-a)-(u-a) by ring]
    exact dvd_sub right left
  apply out
  refine mem_grids.mpr ⟨?_,sz,ap⟩
  intro x hx
  rw [eq]
  refine mem_filter.mpr ⟨sub hx,?_⟩
  rw [show x-a = (x-u)+(u-a) by ring]
  exact dvd_add (dvd_trans dv (ap.line.divides qu hx)) left

private theorem packed (eq : U = residue X d a)
    (hq : Q ∈ grids X j \ grids U j) :
    ((Q ∩ U).erase (hi Q)).card ≤ (Q \ U).card ∧
    ((Q ∩ U).erase (lo Q)).card ≤ (Q \ U).card := by
  have lq := (mem_grids.mp (mem_sdiff.mp hq).1).2.2.line
  constructor
  · apply count_inj (fun u : ℤ => u+(step Q:ℤ))
    · intro u hu
      obtain ⟨ne,h⟩ := mem_erase.mp hu
      obtain ⟨qu,pu⟩ := mem_inter.mp h
      have qv := lq.next qu (hi_mem lq.ne) (lt_of_le_of_ne (le_hi qu) ne)
      refine mem_sdiff.mpr ⟨qv,fun hv => isolated eq hq pu hv qu ?_⟩
      omega
    intro x _ y _ h
    omega
  apply count_inj (fun u : ℤ => u-(step Q:ℤ))
  · intro u hu
    obtain ⟨ne,h⟩ := mem_erase.mp hu
    obtain ⟨qu,pu⟩ := mem_inter.mp h
    have qv := lq.prev (lo_mem lq.ne) qu (lt_of_le_of_ne (lo_le qu) ne.symm)
    refine mem_sdiff.mpr ⟨qv,fun hv => isolated eq hq hv pu qv ?_⟩
    omega
  intro x _ y _ h
  omega

private theorem sparse (eq : U = residue X d a) (hq : Q ∈ grids X j \ grids U j) :
    j ≤ 2*(Q \ U).card := by
  have count := card_sdiff_add_card_inter Q U
  have sz := (mem_grids.mp (mem_sdiff.mp hq).1).2.1
  have upper := (packed eq hq).1
  by_cases hit : hi Q ∈ Q ∩ U
  · rw [card_erase_of_mem hit] at upper
    omega
  rw [erase_eq_of_notMem hit] at upper
  omega

theorem on_residue (eq : U = residue X d a) (extra : X.card = U.card+r)
    (big : 2*r < j) : grids X j ⊆ grids U j := by
  intro Q hQ
  by_contra out
  have sub : Q \ U ⊆ X \ U := by
    intro x hx
    obtain ⟨l,b⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_grids.mp hQ).1 l,b⟩
  have inside : U ⊆ X := by rw [eq]; exact filter_subset ..
  have count := card_le_card sub
  rw [card_sdiff_of_subset inside] at count
  have := sparse eq (mem_sdiff.mpr ⟨hQ,out⟩)
  omega

private theorem endpoints (eq : U = residue X d a) (extra : X.card = U.card+r)
    (pos : 2 ≤ r) (hq : Q ∈ grids X (2*r) \ grids U (2*r)) :
    lo (X \ U) = lo Q + (step Q:ℤ) ∧ hi (X \ U) = hi Q - (step Q:ℤ) := by
  obtain ⟨sub,sz,ap⟩ := mem_grids.mp (mem_sdiff.mp hq).1
  have inside : U ⊆ X := by rw [eq]; exact filter_subset ..
  have rem : (X \ U).card = r := by rw [card_sdiff_of_subset inside]; omega
  have incl : Q \ U ⊆ X \ U := by
    intro x hx
    obtain ⟨l,b⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨sub l,b⟩
  have upper := card_le_card incl
  have lower := sparse eq hq
  have same : Q \ U = X \ U := eq_of_subset_of_card_le incl (by omega)
  have count := card_sdiff_add_card_inter Q U
  obtain ⟨right,left⟩ := packed eq hq
  have top : hi Q ∈ U := by
    by_contra h
    rw [erase_eq_of_notMem (show hi Q ∉ Q ∩ U from fun h' => h (mem_inter.mp h').2)] at right
    omega
  have bot : lo Q ∈ U := by
    by_contra h
    rw [erase_eq_of_notMem (show lo Q ∉ Q ∩ U from fun h' => h (mem_inter.mp h').2)] at left
    omega
  have l := lo_mem ap.ne
  have u := hi_mem ap.ne
  have lt := card_ge_two.mp (show 2 ≤ Q.card by omega)
  have first := ap.line.next l u lt
  have last := ap.line.prev l u lt
  have lf : lo Q + (step Q:ℤ) ∈ Q \ U :=
    mem_sdiff.mpr ⟨first,fun h => isolated eq hq bot h l (by omega)⟩
  have rt : hi Q - (step Q:ℤ) ∈ Q \ U :=
    mem_sdiff.mpr ⟨last,fun h => isolated eq hq h top last (by omega)⟩
  rw [← same]
  have ne : (Q \ U).Nonempty := ⟨_,lf⟩
  constructor
  · obtain ⟨hl,miss⟩ := mem_sdiff.mp (lo_mem ne)
    have unequal : lo Q ≠ lo (Q \ U) := fun h => miss (h ▸ bot)
    have gap := ap.line.sep l hl (lt_of_le_of_ne (lo_le hl) unequal)
    have := lo_le lf
    omega
  obtain ⟨hr,miss⟩ := mem_sdiff.mp (hi_mem ne)
  have unequal : hi (Q \ U) ≠ hi Q := fun h => miss (h.symm ▸ top)
  have gap := ap.line.sep hr u (lt_of_le_of_ne (le_hi hr) unequal)
  have := le_hi rt
  omega

theorem unique (eq : U = residue X d a) (extra : X.card = U.card+r)
    (pos : 2 ≤ r) : (grids X (2*r) \ grids U (2*r)).card ≤ 1 := by
  apply card_le_one.mpr
  intro Q hq R hr
  obtain ⟨lq,uq⟩ := endpoints eq extra pos hq
  obtain ⟨lr,ur⟩ := endpoints eq extra pos hr
  obtain ⟨_,nq,aq⟩ := mem_grids.mp (mem_sdiff.mp hq).1
  obtain ⟨_,nr,ar⟩ := mem_grids.mp (mem_sdiff.mp hr).1
  have width (S : Block) (sz : S.card = 2*r+1) (ap : AP S)
      (l : lo (X \ U) = lo S + (step S:ℤ)) (u : hi (X \ U) = hi S - (step S:ℤ)) :
      hi (X \ U) - lo (X \ U) = (2*(r:ℤ)-2)*step S := by
    have w := ap.line.width
    rw [show (S.card:ℤ)-1 = 2*(r:ℤ) by omega] at w
    rw [u,l]
    linarith only [w]
  have cmp := (width Q nq aq lq uq).symm.trans (width R nr ar lr ur)
  have stepEq : step Q = step R := by
    have := mul_left_cancel₀ (show 2*(r:ℤ)-2 ≠ 0 by omega) cmp
    omega
  have line := aq.line
  rw [stepEq] at line lq uq
  exact line.ext ar.line (by omega) (by omega)

private theorem core_eq (hp : Longest X P)
    (wire : ∀ x ∈ X, (step P:ℤ) ∣ x-lo P → x ∈ P) :
    P = residue X (step P) (lo P) := by
  ext x
  rw [residue,mem_filter]
  exact ⟨fun hx => ⟨hp.sub hx,hp.ap.line.divides (lo_mem hp.ap.ne) hx⟩,
    fun h => wire x h.1 h.2⟩

theorem tight (hp : Longest X P) (wire : ∀ x ∈ X, (step P:ℤ) ∣ x-lo P → x ∈ P)
    (extra : X.card = P.card+r) (pos : 2 ≤ r) :
    (grids X (2*r) \ grids P (2*r)).card ≤ 1 :=
  unique (core_eq hp wire) extra pos

theorem long (hp : Longest X P) (wire : ∀ x ∈ X, (step P:ℤ) ∣ x-lo P → x ∈ P)
    (extra : X.card = P.card+r) (pos : 2 ≤ r) (big : 2*r < j) :
    grids X j ⊆ grids P j := by
  have _ := pos
  exact on_residue (core_eq hp wire) extra big

end
end Conjectures.Erdos272.Middle.HeightFifteenThreeWire
