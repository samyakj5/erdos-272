module

public import LeanNext.GramBridge

/-!
Progressions of a single step which pairwise intersect all belong to
one progression of that step. We count them there, with an upper
bound on the length of that progression. This gives a useful
improvement at length 10 for a row of size 16 whose longest
progression has length 11.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramBridge
open Finset TriplePrice
open GapCount (A)
open TotientTail (grids mem_grids)
open scoped BigOperators Classical
noncomputable section

variable {X P Q R : Block} {j e d c k : ℕ}

/-- A pool of windows with the same step. Pairwise intersection
ensures that the union fills all missing terms of the same residue. -/
theorem pool {S : Family} (inside : S ⊆ grids X j) (pos : 0 < j) (short : c < 2*j)
    (meet : ∀ Q ∈ S, ∀ R ∈ S, (Q ∩ R).Nonempty)
    (common : ∀ Q ∈ S, step Q = e)
    (cap : ∀ R ⊆ X, Line R e → R.card ≤ c) : S.card ≤ c-j := by
  by_cases ne : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  let U := S.biUnion id
  have line (Q : Block) (hQ : Q ∈ S) : Line Q e := by
    rw [← common Q hQ]
    exact (mem_grids.mp (inside hQ)).2.2.line
  have inc (Q : Block) (hQ : Q ∈ S) : Q ⊆ U :=
    fun _ hx => mem_biUnion.mpr ⟨Q,hQ,hx⟩
  have sub : U ⊆ X := by
    intro x hx
    obtain ⟨Q,hQ,hx⟩ := mem_biUnion.mp hx
    exact (mem_grids.mp (inside hQ)).1 hx
  obtain ⟨V,hV⟩ := ne
  have lv := line V hV
  have lu : Line U e := by
    refine ⟨lv.pos,lv.ne.mono (inc V hV),?_,?_⟩
    · intro x y hx hy
      obtain ⟨Q,hQ,xq⟩ := mem_biUnion.mp hx
      obtain ⟨R,hR,yr⟩ := mem_biUnion.mp hy
      obtain ⟨z,hz⟩ := meet Q hQ R hR
      obtain ⟨zq,zr⟩ := mem_inter.mp hz
      rw [show y-x = (y-z)+(z-x) by ring]
      exact dvd_add ((line R hR).divides zr yr) ((line Q hQ).divides xq zq)
    intro x y t hx hy l u dv
    obtain ⟨Q,hQ,xq⟩ := mem_biUnion.mp hx
    obtain ⟨R,hR,yr⟩ := mem_biUnion.mp hy
    obtain ⟨z,hz⟩ := meet Q hQ R hR
    obtain ⟨zq,zr⟩ := mem_inter.mp hz
    rcases le_total t z with left|right
    · exact inc Q hQ ((line Q hQ).fills xq zq l left dv)
    apply inc R hR
    apply (line R hR).fills zr yr right u
    rw [show t-z = (t-x)-(z-x) by ring]
    exact dvd_sub dv ((line Q hQ).divides xq zq)
  have high := cap U sub lu
  have low := card_le_card (inc V hV)
  rw [(mem_grids.mp (inside hV)).2.1] at low
  have put : S ⊆ grids U j := fun Q hQ =>
    mem_grids.mpr ⟨inc Q hQ,(mem_grids.mp (inside hQ)).2⟩
  have slots := (card_le_card put).trans (Denominator.count_le U j pos)
  rw [LargeHeight.one_step (by omega : j ≤ U.card) (by omega)] at slots
  omega

theorem width_step (lp : Line P d) (lq : Line Q e) (sub : Q ⊆ P)
    (big : P.card-1 < k*(Q.card-1)) : e < k*d := by
  have wide := lp.width_ge (sub (lo_mem lq.ne)) (sub (hi_mem lq.ne))
  rw [lq.width] at wide
  have pos := lp.pos
  have p := card_pos.mpr lp.ne
  have q := card_pos.mpr lq.ne
  have tight : (P.card:ℤ)-1 < (k:ℤ)*((Q.card:ℤ)-1) := by
    rw [show (P.card:ℤ)-1 = ((P.card-1:ℕ):ℤ) by omega,
      show (Q.card:ℤ)-1 = ((Q.card-1:ℕ):ℤ) by omega]
    exact_mod_cast big
  by_contra! large
  have hh : (k:ℤ)*d ≤ (e:ℤ) := by exact_mod_cast large
  have a := mul_le_mul_of_nonneg_left hh (show (0:ℤ) ≤ (Q.card:ℤ)-1 by omega)
  have b := mul_lt_mul_of_pos_right tight (show (0:ℤ) < d by omega)
  linarith only [a,b,wide]

theorem small_multiple (lp : Line P d) (lq : Line Q e) (sub : Q ⊆ P)
    (big : P.card-1 < 3*(Q.card-1)) : e = d ∨ e = 2*d := by
  have high := width_step lp lq sub big
  have pos := lp.pos
  have ep := lq.pos
  obtain ⟨t,ht⟩ := lp.dvd_of_subset lq sub (by omega)
  have upper : t < 3 := by
    by_contra! large
    have := Nat.mul_le_mul_left d large
    omega
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl
  · rw [Nat.mul_zero] at ht
    omega
  · left
    simpa using ht
  · right
    rw [ht,mul_comm]

theorem outside_step (hp : Longest X P) (hq : Q ∈ grids X j)
    (out : Q ∉ grids P j) (ne : (P ∩ Q).Nonempty) : step Q ≠ step P := by
  obtain ⟨sub,size,ap⟩ := mem_grids.mp hq
  intro eq
  have same := ap.line
  rw [eq] at same
  obtain ⟨x,hx⟩ := ne
  obtain ⟨left,right⟩ := mem_inter.mp hx
  exact out (mem_grids.mpr ⟨hp.no_extend hp.ap.line same sub left right,size,ap⟩)

theorem combined (hp : Longest X P) (pos : 0 < j) (small : P.card < 2*j)
    (low : j ≤ P.card) (extra : (grids X j \ grids P j).card ≤ c) :
    (grids X j).card ≤ P.card-j+c := by
  have total := card_sdiff_add_card_inter (grids X j) (grids P j)
  have base := (card_le_card (inter_subset_right : grids X j ∩ grids P j ⊆ grids P j)).trans
    (Denominator.count_le P j pos)
  rw [LargeHeight.one_step low small] at base
  have _ := hp.sub
  omega

private theorem fiveRatio (hp : Longest X P) (size : X.card = 16) (core : P.card = 11)
    (hq : Q ∈ grids X 9 \ grids P 9) :
    step Q = 2*step P ∨ 2*step Q = step P := by
  obtain ⟨hq,out⟩ := mem_sdiff.mp hq
  obtain ⟨sub,nq,ap⟩ := mem_grids.mp hq
  have room := card_le_card (union_subset hp.sub sub)
  have count := card_union_add_card_inter P Q
  have ne : (P ∩ Q).Nonempty := card_pos.mp (by omega)
  have unequal := outside_step hp hq out ne
  have line := (hp.ap.inter ap ne).line
  have p := small_multiple hp.ap.line line inter_subset_left (by omega)
  have q := small_multiple ap.line line inter_subset_right (by omega)
  omega

private theorem fiveMeet (size : X.card = 16) (hq : Q ∈ grids X 9)
    (hr : R ∈ grids X 9) : 4 ≤ (Q ∩ R).card := by
  obtain ⟨sq,nq,_⟩ := mem_grids.mp hq
  obtain ⟨sr,nr,_⟩ := mem_grids.mp hr
  have room := card_le_card (union_subset sq sr)
  have count := card_union_add_card_inter Q R
  omega

private theorem fiveLess (size : X.card = 16) (hq : Q ∈ grids X 9)
    (hr : R ∈ grids X 9) : step Q < 4*step R := by
  have many := fiveMeet size hq hr
  have ne : (Q ∩ R).Nonempty := card_pos.mp (by omega)
  obtain ⟨_,_,aq⟩ := mem_grids.mp hq
  obtain ⟨_,nr,ar⟩ := mem_grids.mp hr
  have line := (aq.inter ar ne).line
  have high := width_step (k := 4) ar.line line inter_subset_right (by omega)
  have dv := aq.line.dvd_of_subset line inter_subset_left (by omega)
  exact lt_of_le_of_lt (Nat.le_of_dvd line.pos dv) high

theorem fiveWindows (hp : Longest X P) (size : X.card = 16) (core : P.card = 11) :
    (grids X 9).card ≤ 4 := by
  suffices (grids X 9 \ grids P 9).card ≤ 2 by
    have h := combined hp (by decide : 0 < 9) (by omega) (by omega) this
    omega
  by_cases ne : (grids X 9 \ grids P 9).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    decide
  obtain ⟨Q,hQ⟩ := ne
  have common (R : Block) (hR : R ∈ grids X 9 \ grids P 9) : step R = step Q := by
    have a := fiveRatio hp size core hQ
    have b := fiveRatio hp size core hR
    have c := fiveLess size (mem_sdiff.mp hQ).1 (mem_sdiff.mp hR).1
    have d := fiveLess size (mem_sdiff.mp hR).1 (mem_sdiff.mp hQ).1
    omega
  refine pool (c := 11) (j := 9) (X := X) sdiff_subset (by decide) (by decide)
    ?_ common ?_
  · intro R hr V hv
    exact card_pos.mp (by
      have := fiveMeet size (mem_sdiff.mp hr).1 (mem_sdiff.mp hv).1
      omega)
  intro R sub line
  exact (hp.longest sub ⟨step Q,line⟩).trans core.le

end
end Conjectures.Erdos272.Middle.GramBridge
