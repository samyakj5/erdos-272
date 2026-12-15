module

public import LeanNext.TripleTinyStep

/-! A step-two row of width at most eight through a central pivot lies
inside the middle interval. The fifteen possible short rows reduce to
at most six through a pair of gap four and three through a pair of
gap six. At an off-centre pivot the full rectangle already suffices. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleTinyStep
open Finset WorstPoint
open TripleInnerStep (D)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {W : Block} {n k : ℕ} {c : ℤ} {e : ℤ × ℤ}

private def tri (k : ℕ) : Finset (ℕ × ℕ) :=
  (range k ×ˢ range k).filter fun v => v.1+v.2 < k

private theorem in_tri {i j : ℕ} : (i,j) ∈ tri k ↔ i+j < k := by
  simp only [tri,mem_filter,mem_product,mem_range]
  omega

private theorem sizes : (tri 5).card = 15 ∧ (tri 3).card = 6 ∧ (tri 2).card = 3 := by
  decide +kernel

private theorem small_rows (line : ∀ S ∈ G, Line S 2)
    (span : ∀ S ∈ G, hi S - lo S ≤ 8)
    (pair : ∀ S ∈ G, e.1 ∈ S ∧ e.2 ∈ S) (gap : (e.2-e.1).natAbs+2*k = 10) :
    G.card ≤ (tri k).card := by
  have l : Star G (min e.1 e.2) := by
    intro S hs
    rcases le_total e.1 e.2 with h|h
    · rw [min_eq_left h]
      exact (pair S hs).1
    rw [min_eq_right h]
    exact (pair S hs).2
  have r : Star G (max e.1 e.2) := by
    intro S hs
    rcases le_total e.1 e.2 with h|h
    · rw [max_eq_right h]
      exact (pair S hs).2
    rw [max_eq_left h]
    exact (pair S hs).1
  apply endpoints line l r
  intro S hs
  have u := lo_le (l hs)
  have v := le_hi (r hs)
  have w := span S hs
  apply in_tri.mpr
  rcases le_total e.1 e.2 with h|h
  · simp only [min_eq_left h,max_eq_right h] at u v ⊢
    omega
  simp only [min_eq_right h,max_eq_left h] at u v ⊢
  omega

private theorem off_centre {m a b : ℕ} (hl : 27 ≤ m) (hu : m ≤ 30) (fit : a+b ≤ m)
    (small : a ≤ 10 ∨ b ≤ 10) : a*b+6 ≤ m^2/4 := by
  have enough : 10*m+6 ≤ m^2/4+100 := by
    rcases (by omega : m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30) with rfl|rfl|rfl|rfl <;> decide
  rcases small with ha|hb
  · have := short fit (by omega : 2*10 ≤ m) ha
    omega
  have := short (by omega : b+a ≤ m) (by omega : 2*10 ≤ m) hb
  rw [Nat.mul_comm b a] at this
  omega

set_option maxHeartbeats 1200000 in
theorem cross (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57) {e f : ℤ × ℤ}
    (he : (e.2-e.1).natAbs = 4) (hf : (f.2-f.1).natAbs = 6)
    (fixed : ∀ S ∈ regular F, S ⊆ D n → TripleSteps.hits {e,f} S) :
    (longProgressions F 3 2).card + 3 ≤ TripleEnd.stepCost (n-1) 2 := by
  let V := longProgressions F 3 2
  let m := (n-1)/2+2
  have hl : 27 ≤ m := by unfold m; omega
  have hh : m ≤ 30 := by unfold m; omega
  change V.card + 3 ≤ m^2/4 - 3
  suffices total : V.card + 6 ≤ m^2/4 by omega
  by_cases many : V.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp many,card_empty]
    exact off_centre (a := 0) (b := 0) hl hh (by omega) (by omega)
  have sub : V ⊆ byStep (regular F) 2 := filter_subset ..
  obtain ⟨p,hp⟩ := byStep_anchor w.good Subset.rfl (many.mono sub)
  have star := hp.star.sub sub
  have line (S : Block) (hs : S ∈ V) := hp.line (sub hs)
  have hb := w.inside.sub (sub.trans (step_sub Subset.rfl 2))
  obtain ⟨U,hU⟩ := many
  have point := mem_board.mp (hb hU (star hU))
  let a := (p-1).toNat/2+1
  let b := ((n:ℤ)-p).toNat/2+1
  let R := range a ×ˢ range b
  have fit : a+b ≤ m := by unfold a b m; omega
  have area : R.card = a*b := by simp [R]
  have in_box (S : Block) (hs : S ∈ V) :
      ((p-lo S).toNat/2,(hi S-p).toNat/2) ∈ R := by
    have bounds := (line S hs).bounds (hb hs)
    simp only [R,mem_product,mem_range,a,b]
    omega
  by_cases small : a ≤ 10 ∨ b ≤ 10
  · have full := endpoints line star star in_box
    rw [area] at full
    have := off_centre hl hh fit small
    omega
  have centre : 21 ≤ p ∧ p ≤ (n:ℤ)-20 := by unfold a b at small; omega
  have included : tri 5 ⊆ R := by
    rintro ⟨i,j⟩ h
    have := in_tri.mp h
    simp only [R,mem_product,mem_range]
    omega
  let A := V.filter fun S => 8 < hi S - lo S
  have long : A.card ≤ (R \ tri 5).card := by
    have incl : A ⊆ V := filter_subset ..
    apply endpoints (fun S h => line S (incl h)) (star.sub incl) (star.sub incl)
    intro S hs
    obtain ⟨hS,big⟩ := mem_filter.mp hs
    refine mem_sdiff.mpr ⟨in_box S hS,?_⟩
    intro h
    have t := in_tri.mp h
    have row := line S hS
    have l := index_of (lo_le (star hS)) (row.divides (lo_mem row.ne) (star hS))
    have r := index_of (le_hi (star hS)) (row.divides (star hS) (hi_mem row.ne))
    omega
  rw [card_sdiff_of_subset included,area,sizes.1] at long
  let B (g : ℤ × ℤ) := V.filter fun S => hi S - lo S ≤ 8 ∧ g.1 ∈ S ∧ g.2 ∈ S
  have charge (g : ℤ × ℤ) (k : ℕ) (gap : (g.2-g.1).natAbs + 2*k = 10) :
      (B g).card ≤ (tri k).card :=
    small_rows (fun S h => line S (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2.1)
      (fun _ h => (mem_filter.mp h).2.2) gap
  have ce := charge e 3 (by omega)
  have cf := charge f 2 (by omega)
  rw [sizes.2.1] at ce
  rw [sizes.2.2] at cf
  have cover : V.card ≤ A.card + (B e ∪ B f).card := by
    apply count_union
    intro S hs
    rcases lt_or_ge 8 (hi S - lo S) with big|tiny
    · exact .inl (mem_filter.mpr ⟨hs,big⟩)
    have inside : S ⊆ D n := by
      intro z hz
      have l := lo_le hz
      have r := le_hi hz
      have l0 := lo_le (star hs)
      have r0 := le_hi (star hs)
      apply mem_Icc.mpr
      omega
    obtain ⟨g,hg,x,y,_⟩ := fixed S (byStep_sub _ _ (sub hs)) inside
    rw [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact .inr (mem_union_left _ (mem_filter.mpr ⟨hs,tiny,x,y⟩))
    exact .inr (mem_union_right _ (mem_filter.mpr ⟨hs,tiny,x,y⟩))
  have cap := (product_bound a b).trans
    (Nat.div_le_div_right (Nat.mul_le_mul fit fit) : (a+b)*(a+b)/4 ≤ m*m/4)
  rw [← sq] at cap
  have cols := card_le_card included
  rw [sizes.1,area] at cols
  have free := card_union_le (B e) (B f)
  omega

end
end Conjectures.Erdos272.Middle.TripleTinyStep
